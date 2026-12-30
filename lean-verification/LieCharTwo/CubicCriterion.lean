import LieCharTwo.CubicTorus
import LieCharTwo.SixSpectrum

namespace LieCharTwo.CubicCriterion

open Module LinearMap CubicTorus

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
local notation "D" => LieDerivation k L L

/-- The three eigenvalues 1,z,z² already detect every linear combination of the powers. -/
theorem powers (z : k) (hz : z^3 = z+1) (A : D)
    (spec : ∀ t : k, t^8 = t → t ≠ 0 → finrank k (End.eigenspace A.toLinearMap t) = 8) :
    LinearIndependent k (triple A) := by
  have nz : z ≠ 0 := by intro h; simp [h] at hz
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  have van : (W z).mulVec c = 0 := by
    funext i
    let t := z^i.val
    have deg : t^8 = t := by unfold t; rw [pow_right_comm,(nodes z hz).1]
    have nt : t ≠ 0 := pow_ne_zero i.val nz
    have big : End.eigenspace A.toLinearMap t ≠ ⊥ := by
      intro h
      have g := spec t deg nt
      rw [h,finrank_bot] at g
      exact absurd g (by decide)
    obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp big
    have e : A x = t • x := End.mem_eigenspace_iff.mp hx
    simp only [Fin.sum_univ_succ,triple,Matrix.cons_val_zero,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero] at eq
    have g := DFunLike.congr_fun eq x
    rw [row,Pi.zero_apply]
    apply (smul_eq_zero.mp (show (t * c 0 + t^2 * c 1 + t^4 * c 2) • x = 0 from ?_)).resolve_right nx
    simp [e] at g
    convert g using 1
    module
  have zero := Matrix.mulVec_injective_of_isUnit (unit z hz) (van.trans (Matrix.mulVec_zero _).symm)
  exact fun i => congrFun zero i

variable [FiniteDimensional k L]

/-- In a restricted centreless algebra a zero weight of dimension n suffices. -/
theorem central {n : ℕ} (T : Frame k L n) (faith : Function.Injective (ad k L))
    (inner : (envelope k L).toSubmodule = range (ad k L)) (dim : finrank k T.H = n) :
    T.SelfCentralizing := by
  have sub (A : D) (h : A ∈ T.C) : A ∈ T.H.map (ad k L) := by
    have g : A ∈ range (ad k L) := by rw [← inner]; exact h.1
    obtain ⟨x,rfl⟩ := g
    refine ⟨x,?_,rfl⟩
    intro i
    have e := h.2 i
    rw [bracket_ad] at e
    have hx : T.op i x = 0 := faith (e.trans (map_zero _).symm)
    simp [hx]
  have le : Submodule.span k (Set.range T.op) ≤ T.H.map (ad k L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply sub _ ⟨T.inside i,?_⟩
    intro j
    ext x
    rw [LieDerivation.lie_apply,T.commute,sub_self]
    rfl
  have eq := Submodule.eq_of_le_of_finrank_eq le (by
    rw [finrank_span_eq_card T.independent,Fintype.card_fin,
      ← (T.H.equivMapOfInjective (ad k L) faith).finrank_eq,dim])
  intro A h
  rw [eq]
  exact sub A h

/-- Nonzero action on one test vector is enough to detect a nonzero row. -/
def Detected (X Y : Submodule k L) : Prop :=
  ∀ x ∈ X, x ≠ 0 → ∃ y ∈ X, ∃ v ∈ Y, ⁅⁅x,y⁆,v⁆ ≠ 0

/-- The diagonal bracket acts by the same nonzero scalar on the entire second space. -/
def RegularPair (X Y : Submodule k L) : Prop :=
  ∀ x ∈ X, x ≠ 0 → ∃ y ∈ X, ∃ c : k, c ≠ 0 ∧ ∀ v ∈ Y, ⁅⁅x,y⁆,v⁆ = c • v

omit [FiniteDimensional k L] in
theorem regular {n : ℕ} (T : Frame k L n) (self : T.SelfCentralizing) (a b : Index n)
    (test : Detected (T.X a) (T.X b)) : RegularPair (T.X a) (T.X b) := by
  intro x hx nx
  obtain ⟨y,hy,v,hv,ne⟩ := test x hx nx
  have h : ad k L ⁅x,y⁆ ∈ T.C := by
    refine ⟨ad_mem _,fun i => ?_⟩
    rw [bracket_ad,LieDerivation.apply_lie_eq_add,hx i,hy i,smul_lie,lie_smul,
      double_zero k,map_zero]
  have all (B : D) (mem : B ∈ Submodule.span k (Set.range T.op)) :
      ∃ c : k, ∀ w ∈ T.X b, B w = c • w := by
    induction mem using Submodule.span_induction with
    | mem B u => obtain ⟨i,rfl⟩ := u; exact ⟨_,fun w hw => hw i⟩
    | zero => exact ⟨0,fun _ _ => by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨c,hc⟩ := p
      obtain ⟨d,hd⟩ := q
      exact ⟨c+d,fun w hw => by rw [LieDerivation.add_apply,hc w hw,hd w hw,add_smul]⟩
    | smul r _ _ p =>
      obtain ⟨c,hc⟩ := p
      exact ⟨r*c,fun w hw => by rw [LieDerivation.smul_apply,hc w hw,mul_smul]⟩
  obtain ⟨c,hc⟩ := all _ (self _ h)
  simp only [ad_apply] at hc
  refine ⟨y,hy,c,?_,hc⟩
  intro zero
  exact ne (by rw [hc v hv,zero,zero_smul])

omit [FiniteDimensional k L] [CharP k 2] in
/-- A rank test with one vector and one coordinate, as in grading59.py. -/
theorem of_matrix {m : ℕ} (X Y : Submodule k L) (u : Fin m → L)
    (span : Submodule.span k (Set.range u) = X) (v : L) (hv : v ∈ Y) (p : Dual k L)
    (M : Matrix (Fin m) (Fin m) k)
    (entry : ∀ i j, M i j = p ⁅⁅u i,u j⁆,v⁆) (inv : M.det ≠ 0) : Detected X Y := by
  intro x hx ne
  rw [← span,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,rfl⟩ := hx
  by_contra h
  push Not at h
  have zero : ∑ i, c i • M.row i = 0 := by
    funext j
    have hj : u j ∈ X := by rw [← span]; exact Submodule.subset_span ⟨j,rfl⟩
    have g := congrArg p (h (u j) hj v hv)
    simp only [sum_lie,smul_lie (R := k),map_sum,map_smul,map_zero] at g
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    change ∑ i, c i • M i j = (0 : k)
    simp_rw [entry]
    exact g
  have rows : LinearIndependent k M.row := Matrix.linearIndependent_rows_of_det_ne_zero inv
  have vanish := Fintype.linearIndependent_iff.mp rows c zero
  exact ne (by simp [vanish])

/-- Powers which exhaust the centralizer rule out even a central kernel of ad. -/
theorem faithful {n : ℕ} (x : L) (inner : (envelope k L).toSubmodule = range (ad k L))
    (dim : finrank k (ker (ad k L x).toLinearMap) = n)
    (li : LinearIndependent k (fun i : Fin n => GeneralRank.power (ad k L x) i.val)) :
    Function.Injective (ad k L) := by
  let A := ad k L x
  let Z := ker A.toLinearMap
  let f := (ad k L).domRestrict Z
  have sub : Submodule.span k (Set.range (fun i : Fin n => GeneralRank.power A i.val)) ≤ range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : GeneralRank.power A i.val ∈ range (ad k L) := by
      rw [← inner]; exact GeneralRank.powers_mem (ad_mem x) _
    obtain ⟨y,hy⟩ := he
    have zero (m : ℕ) : GeneralRank.power A m x = 0 := by
      induction m with
      | zero => rw [GeneralRank.power]; simp [A]
      | succ m ih => rw [GeneralRank.power,square_apply,ih,map_zero]
    have mem : y ∈ Z := by
      change ad k L x (y) = 0
      rw [ad_apply]
      rw [← lie_skew,← ad_apply (k := k),hy,zero,neg_zero]
    exact ⟨⟨y,mem⟩,hy⟩
  have big := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_fin] at big
  have eq := f.finrank_range_add_finrank_ker
  have small : finrank k Z = n := dim
  have inj : Function.Injective f := ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  intro u v h
  have he : ad k L (u-v) = 0 := by rw [map_sub,h,sub_self]
  have mem : u-v ∈ Z := by
    change ad k L x (u-v) = 0
    rw [ad_apply]
    rw [← lie_skew,← ad_apply (k := k),he,LieDerivation.zero_apply,neg_zero]
  have e : (⟨u-v,mem⟩ : Z) = 0 := inj (he.trans (map_zero f).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val e)

/-- Rank and centralizer from the operator, with an optional predicate on pairs. -/
theorem from_matrix [IsAlgClosed k] (z : k) (hz : z^3 = z+1)
    (b : Basis SixSpectrum.I k L) (x : L)
    (sq : ∀ i, square (ad k L (b i)) ∈ range (ad k L))
    (h : LinearMap.toMatrix b b (ad k L x).toLinearMap =
      (PackedEight.mat z SixSpectrum.operatorT).transpose)
    (P : Submodule k L → Submodule k L → Prop)
    (pairs : ∀ t u : k, t^8 = t → u^8 = u → t ≠ 0 → u ≠ 0 → t ≠ u →
      P (End.eigenspace (ad k L x).toLinearMap t)
        (End.eigenspace (ad k L x).toLinearMap u)) :
    Function.Injective (ad k L) ∧ HasRank k L 3 ∧ ∃ T : Frame k L 3, T.SelfCentralizing ∧ finrank k T.H = 3 ∧ T.Full 8 ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → P (T.X a) (T.X b) := by
  let A := ad k L x
  obtain ⟨cyc,dim,spec⟩ := SixSpectrum.spectrum z hz A.toLinearMap b h
  have cycle : square (square (square A)) = A := by
    ext v
    exact DFunLike.congr_fun cyc v
  have li : LinearIndependent k (fun i : Fin 3 => GeneralRank.power A i.val) := by
    have eq : (fun i : Fin 3 => GeneralRank.power A i.val) = triple A := by
      funext i; fin_cases i <;> rfl
    rw [eq]; exact powers z hz A spec
  have faith := faithful x (restricted b b.span_eq sq) dim li
  obtain ⟨rank,T,he,full,tests⟩ := certify b b.span_eq sq faith A ⟨x,rfl⟩ cycle
    (powers z hz A spec) dim spec P pairs
  have d : finrank k T.H = 3 := he.symm ▸ dim
  have self := central T faith (restricted b b.span_eq sq) d
  exact ⟨faith,rank,T,self,d,full,tests⟩

/-- The remaining inputs of note 214 after certifying the concrete adjoint matrix. -/
theorem rank_three [IsAlgClosed k] (z : k) (hz : z^3 = z+1)
    (b : Basis SixSpectrum.I k L) (x : L)
    (sq : ∀ i, square (ad k L (b i)) ∈ range (ad k L))
    (h : LinearMap.toMatrix b b (ad k L x).toLinearMap =
      (PackedEight.mat z SixSpectrum.operatorT).transpose)
    (pairs : ∀ t u : k, t^8 = t → u^8 = u → t ≠ 0 → u ≠ 0 → t ≠ u →
      Detected (End.eigenspace (ad k L x).toLinearMap t)
        (End.eigenspace (ad k L x).toLinearMap u)) :
    Function.Injective (ad k L) ∧ HasRank k L 3 ∧ ∃ T : Frame k L 3, T.SelfCentralizing ∧ finrank k T.H = 3 ∧ T.Full 8 ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b) := by
  obtain ⟨faith,rank,T,self,d,full,tests⟩ := from_matrix z hz b x sq h Detected pairs
  exact ⟨faith,rank,T,self,d,full,fun a b ha hb ne => regular T self a b (tests a b ha hb ne)⟩

end LieCharTwo.CubicCriterion
