import Mathlib

namespace LieCharTwo.TransportEnd

open Module LinearMap

variable {k E H : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup H] [Module k H] (g : E ≃ₗ[k] H)

def push : End k E →ₗ[k] End k H where
  toFun D := g.toLinearMap.comp (D.comp g.symm.toLinearMap)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem act (D : End k E) (x : E) : push g D (g x) = g (D x) := by simp [push]

theorem faithful {D F : End k H} (e : ∀ x, D (g x) = F (g x)) : D = F := by
  ext y
  obtain ⟨x,rfl⟩ := g.surjective y
  exact e x

theorem one : push g 1 = 1 := by
  apply faithful g
  intro x
  rw [act,one_apply_eq_self,one_apply_eq_self]

theorem mul (D F : End k E) : push g (D*F) = push g D * push g F := by
  apply faithful g
  intro x
  rw [act,mul_apply_eq_comp,mul_apply_eq_comp,act,act]

theorem cancel (D : End k E) : push g.symm (push g D) = D := by
  apply faithful g.symm
  intro x
  rw [act]
  obtain ⟨y,rfl⟩ := g.surjective x
  rw [act,g.symm_apply_apply,g.symm_apply_apply]

variable (B : LinearMap.BilinForm k E) (C : LinearMap.BilinForm k H)
  (s : ∀ x y, C (g x) (g y) = B x y)

include s in
theorem alternates (D : End k E) (h : ∀ u, B (D u) u = 0) : ∀ v, C (push g D v) v = 0 := by
  intro v
  obtain ⟨u,rfl⟩ := g.surjective v
  rw [act,s,h]

include s in
theorem wedge (x y : E) : push g ((B y).smulRight x + (B x).smulRight y) =
    (C (g y)).smulRight (g x) + (C (g x)).smulRight (g y) := by
  apply faithful g
  intro u
  simp only [act,LinearMap.add_apply,smulRight_apply,map_add,map_smul,s]

end LieCharTwo.TransportEnd
