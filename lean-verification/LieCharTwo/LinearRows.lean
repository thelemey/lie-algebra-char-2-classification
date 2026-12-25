import LieCharTwo.ProjectiveSL
import LieCharTwo.DimensionsTwo

namespace LieCharTwo.PSL
open Model Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type*} [Field k] {n : ℕ}

attribute [local instance] simple
variable [CharP k 2] {i j : I n}

theorem root_sq {i j : I n} (h : i ≠ j) (z : G k n) :
    ⁅root (k := k) i j h,⁅root (k := k) i j h,z⁆⁆ = 0 := by
  let x : G k n := root i j h
  have hz : x.val*x.val = 0 := by
    change (E i j * E i j : M k n) = 0
    exact Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  change ⁅x,⁅x,z⁆⁆ = 0
  apply Subtype.ext
  rw [comm,comm,mul_sub,sub_mul,← mul_assoc x.val x.val,mul_assoc x.val z.val x.val,
    mul_assoc z.val x.val x.val,hz,zero_mul,mul_zero,zero_sub,sub_zero,
    sub_eq_add_neg,← neg_add,double_zero k,neg_zero]
  rfl

theorem tor_sq (a b : I n) (z : G k n) :
    ⁅tor (k := k) a b,⁅tor (k := k) a b,z⁆⁆ = ⁅tor (k := k) a b,z⁆ := by
  apply Subtype.ext
  ext i j
  rw [comm_diag (tor_diag _ _),comm_diag (tor_diag _ _),tor_value,tor_value]
  simp only [sub_eq_add_neg,neg]
  split_ifs <;> simp [twice]

/-- Restrictedness follows on generators, before any rank computation. -/
theorem restricted (k : Type*) [Field k] [CharP k 2] (n : ℕ) :
    (envelope k (Q k n)).toSubmodule = range (ad k (Q k n)) := by
  let U := (Frame.closedSquares k (Q k n)).comap (π (n := n)).toLinearMap
  have all : ∀ x, x ∈ U := by
    apply generate
    · intro i j h
      change square (ad k (Q k n) (π (root i j h))) ∈ range (ad k (Q k n))
      refine ⟨0,?_⟩
      ext z
      obtain ⟨v,rfl⟩ := onto k n z
      rw [square_apply,ad_apply,ad_apply,ad_apply,zero_lie,← LieHom.map_lie,← LieHom.map_lie,
        root_sq,map_zero]
    · intro a b
      change square (ad k (Q k n) (π (tor a b))) ∈ range (ad k (Q k n))
      refine ⟨π (tor a b),?_⟩
      ext z
      obtain ⟨v,rfl⟩ := onto k n z
      rw [square_apply,ad_apply,ad_apply,← LieHom.map_lie,← LieHom.map_lie,tor_sq]
  let J := range (ad k (Q k n))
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
      obtain ⟨y,rfl⟩ := onto k n x
      exact all y
  · rintro D ⟨x,rfl⟩; exact ad_mem x

def op (k : Type*) [Field k] [CharP k 2] (n : ℕ) (i : Fin 2) : LieDerivation k (Q k n) (Q k n) :=
  ad k (Q k n) (π (tor (idx n i) (z n)))

theorem coeff (r s c : k)
    (eq : (r • tor (idx n 0) (z n) + s • tor (idx n 1) (z n) : G k n).val = c • (1 : M k n)) :
    r = 0 ∧ s = 0 := by
  have at_i (i : I n) : r * (tor (idx n 0) (z n) : G k n).val i i +
      s * (tor (idx n 1) (z n) : G k n).val i i = c := by
    change (r • tor (idx n 0) (z n) + s • tor (idx n 1) (z n) : G k n).val i i = c
    rw [eq]; simp
  have a : r = c := by simpa [tor_value,idx,z] using at_i (idx n 0)
  have b : s = c := by simpa [tor_value,idx,z] using at_i (idx n 1)
  subst r; subst s
  have e : 0 = c := by simpa [tor_value,idx,z,twice] using at_i (z n)
  exact ⟨e.symm,e.symm⟩

theorem independent (k : Type*) [Field k] [CharP k 2] (n : ℕ) [hn : Fact (n ≤ 1)] : LinearIndependent k (op k n) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a e i
  rw [Fin.sum_univ_two] at e
  change a 0 • ad k (Q k n) (π (tor (idx n 0) (z n))) + a 1 • ad k (Q k n) (π (tor (idx n 1) (z n))) = 0 at e
  rw [← map_smul (ad k (Q k n)),← map_smul (ad k (Q k n)),← map_add,← map_zero (ad k (Q k n))] at e
  have f := simple_ad_injective e
  rw [← map_smul,← map_smul,← map_add] at f
  obtain ⟨c,h⟩ := central_scalar hn.out (zero_iff.mp f)
  obtain ⟨p,q⟩ := coeff _ _ _ h
  fin_cases i
  · exact p
  · exact q

def frame (k : Type*) [Field k] [CharP k 2] (n : ℕ) [hn : Fact (n ≤ 1)] : Frame k (Q k n) 2 where
  op := op k n
  inside _ := ad_mem _
  independent := independent k n
  commute := by
    intro i j z
    obtain ⟨v,rfl⟩ := onto k n z
    simp only [op,ad_apply,← LieHom.map_lie]
    apply congrArg π
    apply Subtype.ext
    ext a b
    simp only [comm_diag (tor_diag _ _)]
    exact mul_left_comm _ _ _
  idem := by
    intro i z
    obtain ⟨v,rfl⟩ := onto k n z
    simp only [op,ad_apply,← LieHom.map_lie,tor_sq]

theorem diagonal (hn : n ≤ 1) (x : G k n) (h : ∀ i, π ⁅tor (k := k) (idx n i) (z n),x⁆ = 0) :
    Diag x := by
  intro i j ne
  have g : ∃ t, ¬(side t i ↔ side t j) := by
    rcases sep hn i j ne with e | e
    · exact ⟨1,e⟩
    · exact ⟨0,e⟩
  obtain ⟨t,ht⟩ := g
  obtain ⟨c,e⟩ := central_scalar hn (zero_iff.mp (h t))
  rw [← separate ht,e]; simp [ne]

theorem diagonal_span (hn : n ≤ 1) (x : G k n) (hx : Diag x) :
    ∃ r s : k, π x = r • π (tor (idx n 0) (z n)) + s • π (tor (idx n 1) (z n)) := by
  let d (i : I n) := x.val i i
  let u := d (idx n 0) + d (idx n 1) + d (z n)
  let r := d (idx n 0) - u
  let s := d (idx n 1) - u
  have other (i : I n) (a : i ≠ idx n 0) (b : i ≠ idx n 1) (c : i ≠ z n) : d i = u := by
    have g : (∑ i, d i) = 0 := x.2
    unfold u
    interval_cases n
    · exact ((by decide : ∀ i : I 0, i ≠ idx 0 0 → i ≠ idx 0 1 → i ≠ z 0 → False) i a b c).elim
    · have h := (by decide : ∀ i : I 1, i ≠ idx 1 0 → i ≠ idx 1 1 → i ≠ z 1 → i = 3) i a b c
      rw [h]; change d 3 = d 0 + d 1 + d 2
      rw [Fin.sum_univ_four] at g
      exact (neg_eq_of_add_eq_zero_right g).symm.trans (neg _)
  refine ⟨r,s,?_⟩
  rw [← map_smul,← map_smul,← map_add,← sub_eq_zero,← map_sub,zero_iff]
  apply scalar_central u
  ext i j
  change x.val i j - (r * (tor (idx n 0) (z n) : G k n).val i j +
    s * (tor (idx n 1) (z n) : G k n).val i j) = _
  by_cases e : i = j
  · subst j; rw [tor_value,tor_value,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    by_cases a : i = idx n 0
    · subst i; simp [idx,z,r,d]
    by_cases b : i = idx n 1
    · subst i; simp [idx,z,s,d]
    by_cases c : i = z n
    · subst i; simp [idx,z,r,s,u,d,sub_eq_add_neg,neg,add_assoc,add_left_comm,add_comm,twice]
    simp [a,b,c]; exact other i a b c
  rw [hx i j e,tor_diag _ _ _ _ e,tor_diag _ _ _ _ e]; simp [e]

theorem self (k : Type*) [Field k] [CharP k 2] (n : ℕ) [hn : Fact (n ≤ 1)] : (frame k n).SelfCentralizing := by
  intro D h
  have hD : D ∈ (envelope k (Q k n)).toSubmodule := h.1
  rw [restricted] at hD
  obtain ⟨z,rfl⟩ := hD
  obtain ⟨x,rfl⟩ := onto k n z
  have diag : Diag x := by
    apply diagonal hn.out
    intro i
    apply simple_ad_injective (k := k)
    rw [LieHom.map_lie,map_zero,← ad_apply (k := k),← bracket_ad]
    exact h.2 i
  obtain ⟨r,s,e⟩ := diagonal_span hn.out x diag
  rw [e,map_add,map_smul,map_smul]
  have mem (i : Fin 2) : op k n i ∈ Submodule.span k (Set.range (frame k n).op) :=
    Submodule.subset_span ⟨i,rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ r (mem 0)) (Submodule.smul_mem _ s (mem 1))

theorem row (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) [hn : Fact (n ≤ 1)] :
    (model k n).Row2 (2+2*n) 2 (8+6*n) := by
  have rank : HasRank k (Q k n) 2 := (self k n).hasRank
  have dim := dim_Q k n hn.out
  refine ⟨rank,?_,?_,?_⟩
  · change finrank k (Q k n) = _; omega
  · change finrank k (envelope k (Q k n)).toSubmodule = _
    rw [restricted,LinearMap.finrank_range_of_inj simple_ad_injective,dim]
  intro T
  change Frame k (Q k n) 2 at T
  obtain ⟨d,h⟩ := T.rank_two_full rank
  have big : 1 < d := by
    have g := h.1
    by_contra! e
    have a : d = 1 := by omega
    subst d
    have b := (T.one_iff_three rank).mp h
    omega
  obtain ⟨e,g,_⟩ := Frame.Characters.regular_big rank h big
  exact ⟨(show d = 2+2*n by omega) ▸ h,g⟩

theorem middle_rows (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] :
    ∃ B C : Model k, B.ProjectiveSL 3 ∧ C.ProjectiveSL 4 ∧ B.Row2 2 2 8 ∧ C.Row2 4 2 14 := by
  let : Fact (0 ≤ (1 : ℕ)) := ⟨by decide⟩
  let : Fact (1 ≤ (1 : ℕ)) := ⟨by decide⟩
  exact ⟨model k 0,model k 1,presentation k 0,presentation k 1,row k 0,row k 1⟩

end LieCharTwo.PSL
