import Mathlib

namespace LieCharTwo.ExtensionAction

open Module LinearMap

variable {k E : Type*} [Field k] [LieRing E] [LieAlgebra k E] (S : LieIdeal k E)

def act : E →ₗ[k] LieDerivation k S S where
  toFun x := {
    toLinearMap := {
      toFun := fun y => ⟨⁅x,(y : E)⁆,S.lie_mem y.property⟩
      map_add' := by intros; apply Subtype.ext; exact lie_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact lie_smul _ _ _ }
    leibniz' := by
      intro y z
      apply Subtype.ext
      change ⁅x,⁅(y : E),(z : E)⁆⁆ = ⁅(y : E),⁅x,(z : E)⁆⁆ - ⁅(z : E),⁅x,(y : E)⁆⁆
      rw [leibniz_lie,sub_eq_add_neg,lie_skew,add_comm] }
  map_add' := by intro x y; ext z; exact add_lie _ _ _
  map_smul' := by intro r x; ext z; exact smul_lie _ _ _

theorem apply (x : E) (y : S) : (act S x y : E) = ⁅x,(y : E)⁆ := rfl

theorem bracket (x y : E) : ⁅act S x,act S y⁆ = act S ⁅x,y⁆ := by
  ext z
  change ⁅x,⁅y,(z : E)⁆⁆ - ⁅y,⁅x,(z : E)⁆⁆ = ⁅⁅x,y⁆,(z : E)⁆
  rw [leibniz_lie,add_sub_cancel_right]

variable {z f : E} (hf : f ∈ S) (sq : ∀ x : E, ⁅z,x⁆ = ⁅f,⁅f,x⁆⁆)
  (span : ∀ x : E, ∃ y : S, ∃ c : k, (y : E) + c • z = x)

include hf sq span in
theorem central {x : E} (h : act S x = 0) : ∀ y : E, ⁅x,y⁆ = 0 := by
  have t (v : S) : ⁅x,(v : E)⁆ = 0 := by rw [← apply S,h]; rfl
  have a : ⁅x,z⁆ = 0 := by
    rw [← lie_skew,sq,← lie_skew f x,show ⁅x,f⁆ = 0 from t ⟨f,hf⟩,neg_zero,lie_zero,neg_zero]
  intro y
  obtain ⟨u,c,rfl⟩ := span y
  rw [lie_add,t,lie_smul,a,smul_zero,zero_add]

end LieCharTwo.ExtensionAction
