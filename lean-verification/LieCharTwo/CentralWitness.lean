import Mathlib

namespace LieCharTwo.CentralWitness

open Module LinearMap

variable {k X : Type*} [Field k] [AddCommGroup X] [Module k X]
  (B : LinearMap.BilinForm k X) (N : End k X)
  (nd : B.Nondegenerate) (sym : ∀ a b, B a b = B b a)
  (adj : ∀ a b, B (N a) b = B a (N b)) (sq : ∀ a, N (N a) = 0)

include nd in
theorem dual (x : X) (nx : x ≠ 0) : ∃ t, B x t = 1 := by
  obtain ⟨y,h⟩ : ∃ y, B x y ≠ 0 := by
    by_contra! h
    exact nx (nd.1 x h)
  exact ⟨(B x y)⁻¹ • y,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩

include nd sym adj in
theorem transverse (x : X) (nx : x ≠ 0)
    (rk : 2 < finrank k (range N) ∨ (x ∉ range N ∧ N ≠ 0)) :
    ∃ d, B x d = 0 ∧ N d ∉ k ∙ x := by
  obtain ⟨y,hy⟩ := dual B nd x nx
  by_contra! h
  have sub : range N ≤ (k ∙ x) ⊔ (k ∙ N y) := by
    rintro _ ⟨v,rfl⟩
    have w := h (v - B x v • y) (by rw [map_sub,map_smul,smul_eq_mul,hy,mul_one,sub_self])
    rw [map_sub,map_smul] at w
    exact Submodule.mem_sup.mpr ⟨_,w,_,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),sub_add_cancel _ _⟩
  rcases rk with big|⟨ex,nz⟩
  · have a := Submodule.finrank_mono sub
    have b := Submodule.finrank_sup_add_finrank_inf_eq (k ∙ x) (k ∙ N y)
    have c : finrank k (k ∙ N y) ≤ 1 := by
      by_cases z : N y = 0
      · rw [z,Submodule.span_singleton_eq_bot.mpr rfl]; simp
      rw [finrank_span_singleton z]
    rw [finrank_span_singleton nx] at b
    omega
  have kill (d : X) (hd : B x d = 0) : N d = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h d hd)
    by_cases z : c = 0
    · rw [← hc,z,zero_smul]
    exact (ex ⟨c⁻¹ • d,by rw [map_smul,← hc,inv_smul_smul₀ z]⟩).elim
  have a v : N v = B x v • N y := by
    have t := kill (v - B x v • y) (by rw [map_sub,map_smul,smul_eq_mul,hy,mul_one,sub_self])
    rwa [map_sub,map_smul,sub_eq_zero] at t
  have e : B (N y) y • x = N y := by
    apply LinearMap.ker_eq_bot.mp nd.ker_eq_bot
    ext v
    rw [map_smul,LinearMap.smul_apply,adj y v,a v,map_smul,sym y,smul_eq_mul,smul_eq_mul,mul_comm]
  have z : N y = 0 := by
    by_cases f : B (N y) y = 0
    · rw [← e,f,zero_smul]
    exact (ex ⟨(B (N y) y)⁻¹ • y,by rw [map_smul]; exact (congrArg ((B (N y) y)⁻¹ • ·) e.symm).trans (inv_smul_smul₀ f x)⟩).elim
  apply nz
  ext v
  rw [a v,z,smul_zero,LinearMap.zero_apply]

include nd sym adj sq in
theorem witness (x : X) (nx : x ≠ 0) (hx : N x = 0)
    (rk : 2 < finrank k (range N) ∨ (x ∉ range N ∧ N ≠ 0)) :
    ∃ d e t, B x d = 0 ∧ B x e = 0 ∧ B x t = 0 ∧ B d t = 1 ∧ B d e = 0 ∧ B (N d) e ≠ 0 := by
  obtain ⟨d,hd,ex⟩ := transverse B N nd sym adj x nx rk
  obtain ⟨y,hy⟩ := dual B nd x nx
  obtain ⟨v,hv,nv⟩ : ∃ v, B x v = 0 ∧ B (N d) v ≠ 0 := by
    by_contra! h
    apply ex
    apply Submodule.mem_span_singleton.mpr
    refine ⟨B (N d) y,LinearMap.ker_eq_bot.mp nd.ker_eq_bot ?_⟩
    ext w
    have a := h (w - B x w • y) (by rw [map_sub,map_smul,smul_eq_mul,hy,mul_one,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at a
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm,a]
  let t := (B (N d) v)⁻¹ • N v
  have xt : B x t = 0 := by unfold t; rw [map_smul,← adj,hx,map_zero,LinearMap.zero_apply,smul_zero]
  have dt : B d t = 1 := by unfold t; rw [map_smul,← adj,smul_eq_mul,inv_mul_cancel₀ nv]
  have z : B (N d) t = 0 := by unfold t; rw [map_smul,← adj,sq,map_zero,LinearMap.zero_apply,smul_zero]
  refine ⟨d,v - B d v • t,t,hd,?_,xt,dt,?_,?_⟩
  · rw [map_sub,map_smul,xt,hv,smul_zero,sub_zero]
  · rw [map_sub,map_smul,smul_eq_mul,dt,mul_one,sub_self]
  · rwa [map_sub,map_smul,z,smul_zero,sub_zero]

end LieCharTwo.CentralWitness
