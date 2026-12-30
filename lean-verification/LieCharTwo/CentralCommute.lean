import LieCharTwo.CentralLine

namespace LieCharTwo.CentralCommute

open Module LinearMap

variable {k U V : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (B : LinearMap.BilinForm k U) (P : U →ₗ[k] End k V)
  (nd : B.Nondegenerate) (sym : ∀ a b, B a b = B b a)
  (weyl : ∀ a b x, P a (P b x) = P b (P a x) + B a b • x)

include nd sym weyl

theorem joint {n : ℕ} (dim : finrank k V = 2^n) (S : Submodule k U) (rk : finrank k S = n)
    (iso : ∀ a ∈ S, ∀ b ∈ S, B a b = 0) :
    ∃ (y : V) (w : U), y ≠ 0 ∧ (∀ r ∈ S, P r y = B r w • y) ∧
      ∀ z, (∀ r ∈ S, P r z = B r w • z) → ∃ c : k, z = c • y := by
  let r := Module.finBasisOfFinrankEq k S rk
  choose f hf using fun i => LinearMap.exists_extend (r.coord i)
  let s i := (B.toDual nd).symm (f i)
  have dual i j : B (r i).val (s j) = if i = j then 1 else 0 := by
    rw [sym]
    change (B.toDual nd ((B.toDual nd).symm (f j))) (r i).val = _
    rw [LinearEquiv.apply_symm_apply]
    have t := DFunLike.congr_fun (hf j) (r i)
    simpa [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,eq_comm] using t
  have comm i j x : P (r i).val (P (r j).val x) = P (r j).val (P (r i).val x) := by
    rw [weyl,iso _ (r i).property _ (r j).property,zero_smul,add_zero]
  have pair i j x : P (r i).val (P (s j) x) = P (s j) (P (r i).val x) + if i = j then x else 0 := by
    rw [weyl,dual]
    split <;> simp
  obtain ⟨y,a,hy,ha,uniq⟩ := CentralLine.line dim (fun i => P (r i).val) (fun j => P (s j)) comm pair
  let w := ∑ j, a j • s j
  have evalB i : B (r i).val w = a i := by simp [w,map_sum,dual]
  refine ⟨y,w,hy,?_,fun z hz => uniq z (fun i => by rw [hz _ (r i).property,evalB])⟩
  intro x hx
  let X : S := ⟨x,hx⟩
  change P X.val y = B X.val w • y
  rw [← r.sum_repr X]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,ha,evalB,Finset.sum_smul,smul_eq_mul,mul_smul]

/-- A scalar commutator of two lifts vanishes if their product is alternating. -/
theorem obstruction {n : ℕ} (dim : finrank k V = 2^n) (A C : End k U) (D H : End k V)
    (rk : finrank k (range A) = n) (sq : ∀ x, A (A x) = 0)
    (adj : ∀ x y, B (A x) y = B x (A y)) (adjC : ∀ x y, B (C x) y = B x (C y))
    (ac : ∀ x, C (A x) = A (C x)) (alt : ∀ w, B (A (C w)) w = 0)
    (liftA : ∀ a x, D (P a x) = P a (D x) + P (A a) x)
    (liftC : ∀ a x, H (P a x) = P a (H x) + P (C a) x)
    (c : k) (scalar : ∀ x, D (H x) = H (D x) + c • x) : c = 0 := by
  have iso : ∀ a ∈ range A, ∀ b ∈ range A, B a b = 0 := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [adj,sq,map_zero]
  obtain ⟨y,w,hy,hw,uniq⟩ := joint B P nd sym weyl dim _ rk iso
  obtain ⟨d,hd⟩ := uniq (D y) (by
    rintro _ ⟨x,rfl⟩
    have t := liftA (A x) y
    rw [hw _ (mem_range_self _ _),map_smul,sq,map_zero,LinearMap.zero_apply,add_zero] at t
    exact t.symm)
  obtain ⟨h,hh⟩ := uniq (H y + P (C w) y) (by
    rintro _ ⟨x,rfl⟩
    have t := liftC (A x) y
    rw [hw _ (mem_range_self _ _),map_smul,hw _ (show C (A x) ∈ range A from ⟨C x,(ac x).symm⟩),adjC] at t
    rw [map_add,weyl,hw _ (mem_range_self _ _),map_smul,smul_add]
    rw [t]
    abel)
  have t := congrArg D hh
  rw [map_add,scalar,liftA,hw _ (mem_range_self _ _),alt,zero_smul,add_zero,hd,
    map_smul,map_smul,← add_right_comm,← smul_add,hh,smul_comm d h,map_smul,hd] at t
  exact (smul_eq_zero.mp (add_left_cancel (t.trans (add_zero _).symm))).resolve_right hy

end LieCharTwo.CentralCommute
