import LieCharTwo.Projective
import LieCharTwo.Extreme

namespace LieCharTwo.Sp8
open Model Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra simple
variable {k : Type*} [Field k] [CharP k 2]

theorem root_sq {i j : I} (h : i.1 ≠ j.1) (z : G k) :
    ⁅root (k := k) i j h,⁅root (k := k) i j h,z⁆⁆ = 0 := by
  let x : G k := root i j h
  have hz : x.val*x.val = 0 := nil h
  change ⁅x,⁅x,z⁆⁆ = 0
  apply Subtype.ext
  rw [comm,comm,mul_sub,sub_mul,← mul_assoc x.val x.val,mul_assoc x.val z.val x.val,
    mul_assoc z.val x.val x.val,hz,zero_mul,mul_zero,zero_sub,sub_zero,
    sub_eq_add_neg,← neg_add,double_zero k,neg_zero]
  rfl

theorem tor_sq (a b : Fin 4) (z : G k) :
    ⁅tor (k := k) a b,⁅tor (k := k) a b,z⁆⁆ = ⁅tor (k := k) a b,z⁆ := by
  apply Subtype.ext
  ext i j
  rw [comm_diag (tor_diag _ _),comm_diag (tor_diag _ _),tor_value,tor_value,sub_eq_add_neg,neg]
  split_ifs <;> simp [twice]

/-- Restrictedness follows on generators, before any rank computation. -/
theorem restricted (k : Type*) [Field k] [CharP k 2] :
    (envelope k (Q k)).toSubmodule = range (ad k (Q k)) := by
  let U := (Frame.closedSquares k (Q k)).comap π.toLinearMap
  have all : ∀ x, x ∈ U := by
    apply generate
    · intro i j h
      change square (ad k (Q k) (π (root i j h))) ∈ range (ad k (Q k))
      refine ⟨0,?_⟩
      ext z
      obtain ⟨v,rfl⟩ := onto k z
      rw [square_apply,ad_apply,ad_apply,ad_apply,zero_lie,← LieHom.map_lie,← LieHom.map_lie,
        root_sq,map_zero]
    · intro a b
      change square (ad k (Q k) (π (tor a b))) ∈ range (ad k (Q k))
      refine ⟨π (tor a b),?_⟩
      ext z
      obtain ⟨v,rfl⟩ := onto k z
      rw [square_apply,ad_apply,ad_apply,← LieHom.map_lie,← LieHom.map_lie,tor_sq]
  let J := range (ad k (Q k))
  apply le_antisymm
  · intro D hD
    change Generated D at hD
    induction hD with
    | base x => exact ⟨_,rfl⟩
    | add _ _ u v => exact J.add_mem u v
    | smul r _ u => exact J.smul_mem r u
    | bracket _ _ _ v => exact bracket_inner _ v
    | sq _ u =>
      obtain ⟨x,rfl⟩ := u
      obtain ⟨y,rfl⟩ := onto k x
      exact all y
  · rintro D ⟨x,rfl⟩; exact ad_mem x

def idx (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩

def op (k : Type*) [Field k] [CharP k 2] (i : Fin 2) : LieDerivation k (Q k) (Q k) :=
  ad k (Q k) (π (tor (idx i) 3))

theorem coeff (r s c : k)
    (eq : (r • tor 0 3 + s • tor 1 3 : G k).val = c • (1 : M k)) : r = 0 ∧ s = 0 := by
  have at_i (i : I) : r * (tor 0 3 : G k).val i i + s * (tor 1 3 : G k).val i i = c := by
    change (r • tor 0 3 + s • tor 1 3 : G k).val i i = c
    rw [eq]; simp
  have z : 0 = c := by simpa [tor_value] using at_i (2,0)
  subst c
  constructor
  · simpa [tor_value] using at_i (0,0)
  · simpa [tor_value] using at_i (1,0)

theorem independent (k : Type*) [Field k] [CharP k 2] : LinearIndependent k (op k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a e i
  rw [Fin.sum_univ_two] at e
  change a 0 • ad k (Q k) (π (tor 0 3)) + a 1 • ad k (Q k) (π (tor 1 3)) = 0 at e
  rw [← map_smul (ad k (Q k)),← map_smul (ad k (Q k)),← map_add,← map_zero (ad k (Q k))] at e
  have f := simple_ad_injective e
  rw [← map_smul,← map_smul,← map_add] at f
  obtain ⟨c,h⟩ := central_scalar (zero_iff.mp f)
  obtain ⟨p,q⟩ := coeff _ _ _ h
  fin_cases i
  · exact p
  · exact q

def frame (k : Type*) [Field k] [CharP k 2] : Frame k (Q k) 2 where
  op := op k
  inside _ := ad_mem _
  independent := independent k
  commute := by
    intro i j z
    obtain ⟨v,rfl⟩ := onto k z
    simp only [op,ad_apply,← LieHom.map_lie]
    apply congrArg π
    apply Subtype.ext
    ext a b
    simp only [comm_diag (tor_diag _ _)]
    exact mul_left_comm _ _ _
  idem := by
    intro i z
    obtain ⟨v,rfl⟩ := onto k z
    simp only [op,ad_apply,← LieHom.map_lie,tor_sq]

theorem diagonal (x : G k) (h : ∀ i, π ⁅tor (k := k) (idx i) 3,x⁆ = 0) : Diag x := by
  intro i j ne
  by_cases g : i.1 = j.1
  · have eq := (by decide : ∀ i j : I, i ≠ j → i.1 = j.1 → j = bar i) i j ne g
    rw [eq]; exact (alt _).2 i
  have cases : ∀ i j : I, i.1 ≠ j.1 → ∃ t, ¬(side (idx t) 3 i ↔ side (idx t) 3 j) := by
    unfold side idx; decide
  obtain ⟨t,sep⟩ := cases i j g
  obtain ⟨c,e⟩ := central_scalar (zero_iff.mp (h t))
  rw [← separate (by fin_cases t <;> decide : idx t ≠ 3) sep,e]
  simp [ne]

/-- The diagonal subspace modulo scalars has the two displayed generators. -/
theorem diagonal_span (x : G k) (hx : Diag x) :
    ∃ r s : k, π x = r • π (tor 0 3) + s • π (tor 1 3) := by
  let u := x.val (2,0) (2,0)
  let r := x.val (0,0) (0,0) - u
  let s := x.val (1,0) (1,0) - u
  let y := r • (tor 0 3 : G k) + s • (tor 1 3 : G k) + u • unit k
  have eq : x = y := by
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply detect (x-y).2
    funext p
    have entry (i j : I) : (x-y).val i j = x.val i j - (r * (tor 0 3 : G k).val i j +
        s * (tor 1 3 : G k).val i j + u * (1 : M k) i j) := rfl
    rcases p with p | a
    · let i := p.val.1
      let j := p.val.2
      have ne : i ≠ j := fun e => (ne_of_lt p.2) (congrArg Prod.fst e)
      change (x-y).val i j = 0
      rw [entry,hx i j ne,tor_diag _ _ i j ne,tor_diag _ _ i j ne]
      simp [ne]
    · change (x-y).val (a.castSucc,0) (a.castSucc,0) = 0
      rw [entry,tor_value,tor_value]
      fin_cases a <;> simp [r,s,u]
  refine ⟨r,s,?_⟩
  have z : π (u • unit k) = 0 := zero_iff.mpr (scalar_central u rfl)
  rw [eq]; unfold y; rw [map_add,z,add_zero,map_add,map_smul,map_smul]

theorem self (k : Type*) [Field k] [CharP k 2] : (frame k).SelfCentralizing := by
  intro D h
  have hD : D ∈ (envelope k (Q k)).toSubmodule := h.1
  rw [restricted] at hD
  obtain ⟨z,rfl⟩ := hD
  obtain ⟨x,rfl⟩ := onto k z
  have diag : Diag x := by
    apply diagonal
    intro i
    apply simple_ad_injective (k := k)
    rw [LieHom.map_lie,map_zero,← ad_apply (k := k),← bracket_ad]
    exact h.2 i
  obtain ⟨r,s,e⟩ := diagonal_span x diag
  rw [e,map_add,map_smul,map_smul]
  have mem (i : Fin 2) : op k i ∈ Submodule.span k (Set.range (frame k).op) :=
    Submodule.subset_span ⟨i,rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ r (mem 0)) (Submodule.smul_mem _ s (mem 1))

/-- The last row of the rank two list, for every maximal torus. -/
theorem row (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] : (model k).Row2 8 2 26 :=
  Model.row26 (A := model k) (T := frame k) (dim_Q k) (self k)

end LieCharTwo.Sp8

namespace LieCharTwo.Targets
open Model
universe u
variable (k : Type u) [Field k] [CharP k 2] [IsAlgClosed k]

/-- Attainment in §4 of note 22 without assuming the classification in note 26. -/
theorem rankTwoSharp : ∃ A : Model k, A.Symplectic26 ∧ A.Row2 8 2 26 :=
  ⟨Sp8.model k,Sp8.presentation k,Sp8.row k⟩

def multiplicities : Set ℕ := {d | ∃ A : Model k, A.rank 2 ∧ ∃ T : Frame k A.V 2, T.Full d}

/-- Both the upper bound and its attainment over the given field. -/
theorem note22_max : IsGreatest (multiplicities k) 8 := by
  constructor
  · obtain ⟨A,_,r,_,_,all⟩ := rankTwoSharp k
    obtain ⟨T⟩ := r.1
    exact ⟨A,r,T,(all T).1⟩
  · rintro d ⟨A,r,T,h⟩
    obtain ⟨e,he,full⟩ := rankTwoBound k A r T
    have eq := (h.2 1 one_ne_zero).symm.trans (full.2 1 one_ne_zero)
    simp at he
    omega

theorem note22_least : IsLeast {n : ℕ | ∀ d ∈ multiplicities k, d < n} 9 := by
  have best := note22_max k
  exact ⟨fun _ h => Nat.lt_succ_of_le (best.2 h),fun _ h => h 8 best.1⟩

end LieCharTwo.Targets
