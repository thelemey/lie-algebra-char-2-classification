import Mathlib

namespace LieCharTwo.FourPair

open Module LinearMap

variable {k E L : Type*} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup L] [Module k L]
  (B : LinearMap.BilinForm k E) (dual : ∀ v, v ≠ 0 → ∃ u, B u v = 1)

/- A vector-valued pairing vanishing on orthogonal pairs factors through B. -/
include dual in
theorem factor (H : E →ₗ[k] E →ₗ[k] L) (h : ∀ u v, B u v = 0 → H u v = 0)
    {x y : E} (e : B x y = 1) (u v : E) : H u v = B u v • H x y := by
  have row (z a b : E) (g : B a z = 1) : H b z = B b z • H a z := by
    have t := h (b - B b z • a) z (by rw [map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,g,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at t
    exact sub_eq_zero.mp t
  have col (z a b : E) (g : B z a = 1) : H z b = B z b • H z a := by
    have t := h z (b - B z b • a) (by rw [map_sub,map_smul,g,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul] at t
    exact sub_eq_zero.mp t
  by_cases n : v = 0
  · subst v; simp
  obtain ⟨w,r⟩ := dual v n
  have link (a : E) (g : B a y ≠ 0) : H a v = B a v • H x y := by
    have f : B a ((B a y)⁻¹ • y) = 1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ g]
    rw [col a _ v f,map_smul,row y _ a e,smul_smul (B a y)⁻¹,inv_mul_cancel₀ g,one_smul]
  rw [row v _ u r]
  suffices H w v = H x y by rw [this]
  by_cases a : B w y = 0
  · have g := link (w+x) (by rw [map_add,LinearMap.add_apply,a,e,zero_add]; exact one_ne_zero)
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,link x (e.trans_ne one_ne_zero),
      add_smul,r,one_smul] at g
    exact add_right_cancel g
  rw [link w a,r,one_smul]

variable [FiniteDimensional k E] (dim : finrank k E = 4)

include dim in
theorem third (u v : E) : ∃ w, B v w = 0 ∧ w ∉ (k ∙ u ⊔ k ∙ v : Submodule k E) := by
  let P := (k ∙ u ⊔ k ∙ v : Submodule k E)
  have t := (B v).finrank_range_add_finrank_ker
  have l := Submodule.finrank_le (range (B v))
  rw [finrank_self] at l
  have small (z : E) : finrank k (k ∙ z) ≤ 1 := by
    by_cases hz : z = 0
    · rw [hz,Submodule.span_zero_singleton]; simp
    rw [finrank_span_singleton hz]
  have m : finrank k P ≤ 2 := le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    (Nat.add_le_add (small _) (small _))
  have g : ¬ ker (B v) ≤ P := fun e => by have := Submodule.finrank_mono e; omega
  exact Set.not_subset.mp g

include dual dim in
theorem pair (sym : ∀ u v, B u v = B v u) (w : E) (hw : w ≠ 0) :
    ∃ x y, B x y = 1 ∧ B w x = 0 ∧ B w y = 0 := by
  obtain ⟨a,ha⟩ := dual w hw
  obtain ⟨z,hz,n⟩ := third B dim a w
  have ne : z - B a z • w ≠ 0 := by
    intro e
    exact n (Submodule.mem_sup_right (sub_eq_zero.mp e ▸ Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self w)))
  obtain ⟨u,hu⟩ := dual _ ne
  refine ⟨u - B u w • a,z,?_,?_,hz⟩
  · rw [map_sub,map_smul,smul_eq_mul] at hu
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm (B u w),hu]
  rw [sym,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,ha,smul_eq_mul,mul_one,sub_self]

end LieCharTwo.FourPair
