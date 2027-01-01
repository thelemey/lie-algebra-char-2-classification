import Mathlib

namespace LieCharTwo.WeightLines

open Module LinearMap

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
  (B C : LinearMap.BilinForm k E)
  (d : ∀ v, v ≠ 0 → ∃ u, B u v = 1)
  (s : ∀ u v, B u v = B v u) (t : ∀ u v, C u v = C v u)
  (f : ∀ u v, B u v = 0 → C u v = 0)

include d f in
theorem line (v : E) : ∃ c : k, ∀ u, C u v = c * B u v := by
  by_cases z : v = 0
  · exact ⟨0,fun u => by simp [z]⟩
  obtain ⟨w,e⟩ := d v z
  refine ⟨C w v,fun u => ?_⟩
  have g := f (u - B u v • w) v (by
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,e,mul_one,sub_self])
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm,sub_eq_zero] at g
  exact g

include d in
theorem shared {v w : E} (a : v ≠ 0) (b : w ≠ 0) :
    ∃ x, B x v ≠ 0 ∧ B x w ≠ 0 := by
  obtain ⟨x,u⟩ := d v a
  obtain ⟨y,z⟩ := d w b
  by_cases g : B x w = 0
  · by_cases h : B y v = 0
    · exact ⟨x+y,by simp [u,h],by simp [g,z]⟩
    exact ⟨y,h,z.trans_ne one_ne_zero⟩
  exact ⟨x,u.trans_ne one_ne_zero,g⟩

include d s t f in
theorem scale {u v : E} (e : B u v = 1) (x y : E) : C x y = C u v * B x y := by
  choose c g using line B C d f
  have h (z w : E) (n : B z w ≠ 0) : c w = c z := by
    apply mul_right_cancel₀ n
    rw [← g,t,g,s z w]
  by_cases z : y = 0
  · simp [z]
  have nv : v ≠ 0 := fun l => (zero_ne_one : (0 : k) ≠ 1) (by simpa [l] using e)
  obtain ⟨p,a,b⟩ := shared B d z nv
  rw [g,g,h _ _ a,h _ _ b,e,mul_one]

end LieCharTwo.WeightLines
