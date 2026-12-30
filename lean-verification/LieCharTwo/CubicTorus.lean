import LieCharTwo.GeneralRank

namespace LieCharTwo.CubicTorus

open Module LinearMap GeneralRank

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
local notation "D" => LieDerivation k L L

open Polynomial in
theorem root (K : Type*) [Field K] [IsAlgClosed K] : ∃ z : K, z^3 = z + 1 := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_root ((X : K[X])^3 - (X + 1)) (by
      rw [degree_sub_eq_left_of_degree_lt (by apply lt_of_le_of_lt (degree_add_le _ _); norm_num), degree_X_pow]
      norm_num)
  exact ⟨z,sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using h)⟩

/-- Use the three Frobenius conjugates as nodes of a Vandermonde matrix. -/
theorem nodes (z : k) (h : z^3 = z + 1) :
    z^8 = z ∧ Function.Injective (![z,z^2,z^4] : Fin 3 → k) := by
  have nz : z ≠ 0 := by intro e; simp [e] at h
  have four : z^4 = z^2 + z := by rw [show z^4 = z^3*z by ring,h]; ring
  have a : z^4 ≠ z := by rw [four]; simpa using pow_ne_zero 2 nz
  have b : z^4 ≠ z^2 := by rw [four]; simpa using nz
  have c : z^2 ≠ z := fun e => a (by rw [show z^4 = (z^2)^2 by ring,e,e])
  constructor
  · rw [show z^8 = (z^4)^2 by ring,four,CharTwo.add_sq,← pow_mul]
    rw [show (2:ℕ)*2 = 4 by decide,four,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c,a.symm,b.symm,c.symm]

def triple (A : D) : Fin 3 → D := ![A,square A,square (square A)]

theorem commuting (A : D) (i j : Fin 3) : ⁅triple A i,triple A j⁆ = 0 := by
  have h (i : Fin 3) : triple A i = power A i.val := by fin_cases i <;> rfl
  rw [h,h]
  apply commute
  rw [← lie_skew,commute A A (lie_self _),neg_zero]

def traceOp (A : D) (t : k) : D := t • A + t^2 • square A + t^4 • square (square A)

theorem fixed (A : D) (cycle : square (square (square A)) = A) (t : k) (ht : t^8 = t) :
    square (traceOp A t) = traceOp A t := by
  have a : ⁅A,square A⁆ = 0 := commuting A 0 1
  have b : ⁅A,square (square A)⁆ = 0 := commuting A 0 2
  have c : ⁅square A,square (square A)⁆ = 0 := commuting A 1 2
  simp only [traceOp,Frame.sq_add,Frame.sq_smul,add_lie,smul_lie (R := k),lie_smul (R := k),
    a,b,c,smul_zero,add_zero,cycle,← pow_two,← pow_mul]
  rw [show (4:ℕ)*2 = 8 by decide,ht]
  norm_num
  ac_rfl

theorem expansion (A : D) (z : k) (i : Fin 3) :
    traceOp A (z^i.val) = ∑ j, (Matrix.vandermonde ![z,z^2,z^4]).transpose i j • triple A j := by
  simp [Fin.sum_univ_succ,Matrix.vandermonde_apply,triple,traceOp,pow_right_comm,add_assoc]

theorem independent (A : D) (li : LinearIndependent k (triple A)) (z : k) (hz : z^3 = z+1) :
    LinearIndependent k (fun i : Fin 3 => traceOp A (z^i.val)) := by
  let W := (Matrix.vandermonde ![z,z^2,z^4]).transpose
  have hw : W.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (nodes z hz).2
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  have rows : LinearIndependent k W.row := Matrix.linearIndependent_rows_of_det_ne_zero hw
  apply Fintype.linearIndependent_iff.mp rows c
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  simp only [expansion,Finset.smul_sum,smul_smul] at eq
  rw [Finset.sum_comm] at eq
  simp only [← Finset.sum_smul] at eq
  exact Fintype.linearIndependent_iff.mp li _ eq j

def basis (A : D) (ha : A ∈ envelope k L) (cycle : square (square (square A)) = A)
    (li : LinearIndependent k (triple A)) (z : k) (hz : z^3 = z+1) : Frame k L 3 where
  op i := traceOp A (z^i.val)
  inside i := by
    unfold traceOp
    have h := square_mem ha
    exact Generated.add (Generated.add (Generated.smul _ ha) (Generated.smul _ h))
      (Generated.smul _ (square_mem h))
  independent := independent A li z hz
  commute i j x := by
    have e : ⁅traceOp A (z^i.val),traceOp A (z^j.val)⁆ = 0 := by
      rw [expansion,expansion]
      simp only [sum_lie,lie_sum,smul_lie (R := k),lie_smul (R := k),commuting,
        smul_zero,Finset.sum_const_zero]
    apply sub_eq_zero.mp
    rw [← LieDerivation.lie_apply,e]
    rfl
  idem i x := by
    have h := fixed A cycle (z^i.val) (by rw [pow_right_comm,(nodes z hz).1])
    exact DFunLike.congr_fun h x

/-- Checking the squares on a spanning family suffices, by polarization. -/
theorem restricted {ι : Type*} (v : ι → L) (sp : Submodule.span k (Set.range v) = ⊤)
    (sq : ∀ i, square (ad k L (v i)) ∈ range (ad k L)) :
    (envelope k L).toSubmodule = range (ad k L) := by
  have all : (⊤ : Submodule k L) ≤ Frame.closedSquares k L := by
    rw [← sp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sq i
  let I := range (ad k L)
  apply le_antisymm
  · intro B hB
    change Generated B at hB
    induction hB with
    | base x => exact ⟨_,rfl⟩
    | add _ _ u v => exact I.add_mem u v
    | smul r _ u => exact I.smul_mem r u
    | bracket _ _ _ v => exact bracket_inner _ v
    | sq _ u => obtain ⟨x,rfl⟩ := u; exact all (x := x) trivial
  · rintro B ⟨x,rfl⟩; exact ad_mem x

/-- The kernel in L computes the centralizer in the minimal envelope. -/
theorem kernel_dim [FiniteDimensional k L] (A : D) (faith : Function.Injective (ad k L))
    (inner : (envelope k L).toSubmodule = range (ad k L)) :
    finrank k (centralizer A) = finrank k (ker A.toLinearMap) := by
  have e : centralizer A = (ker A.toLinearMap).map (ad k L) := by
    unfold centralizer
    rw [inner]
    apply le_antisymm
    · rintro B ⟨⟨x,rfl⟩,h⟩
      change ⁅A,ad k L x⁆ = 0 at h
      rw [bracket_ad] at h
      exact ⟨x,faith (h.trans (map_zero _).symm),rfl⟩
    · rintro B ⟨x,h,rfl⟩
      refine ⟨⟨x,rfl⟩,?_⟩
      change A x = 0 at h
      change ⁅A,ad k L x⁆ = 0
      rw [bracket_ad,h,map_zero]
  rw [e]
  exact ((ker A.toLinearMap).equivMapOfInjective (ad k L) faith).finrank_eq.symm

/-- Coefficients of the trace operators for 1,z,z² in the basis of powers of A. -/
def W (z : k) := (Matrix.vandermonde ![z,z^2,z^4]).transpose

theorem unit (z : k) (hz : z^3 = z+1) : IsUnit (W z) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,W,Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (nodes z hz).2

omit [CharP k 2] in
theorem row (z : k) (i : Fin 3) (v : Fin 3 → k) :
    (W z).mulVec v i = z^i.val * v 0 + (z^i.val)^2 * v 1 + (z^i.val)^4 * v 2 := by
  simp [Matrix.mulVec,dotProduct,W,Matrix.vandermonde_apply,Fin.sum_univ_succ,
    pow_right_comm,add_assoc]

/-- Inverting the trace matrix on binary coordinates produces (t,t²,t⁴). -/
theorem decode (z : k) (hz : z^3 = z+1) (a : Index 3) :
    ∃ t : k, t^8 = t ∧ (W z).mulVec ![t,t^2,t^4] = scalar k ∘ a := by
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (unit z hz) (scalar k ∘ a)
  have rot : (![v 2 ^ 2,v 0 ^ 2,v 1 ^ 2] : Fin 3 → k) = v := by
    apply Matrix.mulVec_injective_of_isUnit (unit z hz)
    funext i
    have e : ((W z).mulVec v i)^2 = (W z).mulVec v i := by
      rw [hv,Function.comp_apply,← map_pow]
      congr 1
      exact (by decide : ∀ b : ZMod 2, b^2 = b) (a i)
    rw [row,CharTwo.add_sq,CharTwo.add_sq,mul_pow,mul_pow,mul_pow,
      show ((z^i.val)^4)^2 = z^i.val by rw [← pow_mul,pow_right_comm]; exact congrArg (· ^ i.val) (nodes z hz).1] at e
    rw [row,row]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    convert e using 1
    norm_num [← pow_mul]
    ring
  have t1 : v 0 ^ 2 = v 1 := congrFun rot 1
  have t2 : v 1 ^ 2 = v 2 := congrFun rot 2
  have t0 : v 2 ^ 2 = v 0 := congrFun rot 0
  have f : v 0 ^ 4 = v 2 := by rw [show v 0 ^ 4 = (v 0 ^ 2)^2 by ring,t1,t2]
  refine ⟨v 0,by rw [show v 0 ^ 8 = (v 0 ^ 4)^2 by ring,f,t0],?_⟩
  rw [t1,f,← hv]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The linear functional p detects the three successive iterates simultaneously. -/
theorem recover [FiniteDimensional k L] (z : k) (hz : z^3 = z+1) (A : D) (x : L) (t : k)
    (h : ∀ i : Fin 3, traceOp A (z^i.val) x = (W z).mulVec ![t,t^2,t^4] i • x) :
    A x = t • x := by
  let b := Module.finBasis k L
  apply b.equivFun.injective
  funext j
  let p := b.coord j
  change p (A x) = p (t • x)
  rw [map_smul,smul_eq_mul]
  let u : Fin 3 → k := ![p (A x),p (A (A x)),p (A (A (A (A x))))]
  let v : Fin 3 → k := ![t * p x,t^2 * p x,t^4 * p x]
  suffices u = v from congrFun this 0
  apply Matrix.mulVec_injective_of_isUnit (unit z hz)
  funext i
  have g := congrArg p (h i)
  simp [row,traceOp,add_mul,mul_assoc] at g
  simpa [row,u,v,mul_assoc] using g

theorem spaces [FiniteDimensional k L] (z : k) (hz : z^3 = z+1) (A : D)
    (T : Frame k L 3) (op : ∀ i, T.op i = traceOp A (z^i.val)) (a : Index 3) (t : k)
    (ht : (W z).mulVec ![t,t^2,t^4] = scalar k ∘ a) :
    T.X a = End.eigenspace A.toLinearMap t := by
  ext x
  rw [End.mem_eigenspace_iff]
  constructor
  · intro hx
    apply recover z hz A x t
    intro i
    rw [← op,ht]
    exact hx i
  · intro hx i
    change A x = t • x at hx
    change T.op i x = (scalar k ∘ a) i • x
    rw [op,← ht,row]
    simp [traceOp,hx,add_smul,mul_smul]
    module

/-- The eigenvalue labels add in the field of eight elements and separate weights. -/
theorem labels [FiniteDimensional k L] (z : k) (hz : z^3 = z+1) (A : D)
    (T : Frame k L 3) (op : ∀ i, T.op i = traceOp A (z^i.val)) :
    ∃ f : Index 3 →+ k, Function.Injective f ∧
      ∀ a, f a ^ 8 = f a ∧ T.X a = End.eigenspace A.toLinearMap (f a) := by
  choose f hf e using decode z hz
  have add (a b : Index 3) : f (a+b) = f a + f b := by
    have g : ![f (a+b),f (a+b)^2,f (a+b)^4] =
        ![f a,f a^2,f a^4] + ![f b,f b^2,f b^4] := by
      apply Matrix.mulVec_injective_of_isUnit (unit z hz)
      rw [Matrix.mulVec_add,e,e,e]
      funext i
      simp
    exact congrFun g 0
  have inj : Function.Injective f := by
    intro a b h
    have g := e a
    rw [h,e] at g
    exact funext fun i => (scalar k).injective (congrFun g.symm i)
  have zero : f 0 = 0 := by
    have g := add 0 0
    rw [zero_add] at g
    exact add_left_cancel (g.symm.trans (add_zero (f 0)).symm)
  let F : Index 3 →+ k := { toFun := f, map_add' := add, map_zero' := zero }
  exact ⟨F,inj,fun a => ⟨hf a,spaces z hz A T op a (f a) (e a)⟩⟩

/-- The rank, the seven multiplicities and any pairwise test on the 42 ordered pairs
of nonzero eigenspaces all transfer to the same frame. -/
theorem certify [FiniteDimensional k L] [IsAlgClosed k] {ι : Type*} (v : ι → L)
    (sp : Submodule.span k (Set.range v) = ⊤)
    (sq : ∀ i, square (ad k L (v i)) ∈ range (ad k L))
    (faith : Function.Injective (ad k L)) (A : D) (ha : A ∈ range (ad k L))
    (cycle : square (square (square A)) = A) (li : LinearIndependent k (triple A))
    (dim : finrank k (ker A.toLinearMap) = 3)
    (spec : ∀ t : k, t^8 = t → t ≠ 0 → finrank k (End.eigenspace A.toLinearMap t) = 8)
    (P : Submodule k L → Submodule k L → Prop)
    (pairs : ∀ t u : k, t^8 = t → u^8 = u → t ≠ 0 → u ≠ 0 → t ≠ u →
      P (End.eigenspace A.toLinearMap t) (End.eigenspace A.toLinearMap u)) :
    HasRank k L 3 ∧ ∃ T : Frame k L 3, T.H = ker A.toLinearMap ∧ T.Full 8 ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → P (T.X a) (T.X b) := by
  have inner := restricted v sp sq
  have mem : A ∈ envelope k L := show A ∈ (envelope k L).toSubmodule from inner.symm ▸ ha
  obtain ⟨z,hz⟩ := root k
  let T := basis A mem cycle li z hz
  obtain ⟨f,inj,hf⟩ := labels z hz A T (fun _ => rfl)
  have nz {a : Index 3} (h : a ≠ 0) : f a ≠ 0 := by rw [← map_zero f]; exact inj.ne h
  refine ⟨of_finrank_le T A mem ?_,T,?_,⟨by decide,?_⟩,?_⟩
  · rw [kernel_dim A faith inner,dim]
  · rw [Frame.H,(hf 0).2,map_zero,End.eigenspace_zero]
  · intro a h
    rw [Frame.mult,(hf a).2]
    exact spec _ (hf a).1 (nz h)
  · intro a b h g d
    rw [(hf a).2,(hf b).2]
    exact pairs _ _ (hf a).1 (hf b).1 (nz h) (nz g) (inj.ne d)

end LieCharTwo.CubicTorus
