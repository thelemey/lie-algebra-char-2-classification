import LieCharTwo.RelativeMaps

namespace LieCharTwo.FilteredAction

open Module Corrections FilteredOrder RelativeMaps

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (T : Submodule k L)

theorem law : Law T (LieAlgebra.ad k L) (LieAlgebra.ad k L) := by
  refine ⟨fun x => lie_self x,?_,fun _ _ _ => rfl⟩
  funext x y z
  change ⁅⁅x,y⁆,z⁆ + ⁅⁅y,z⁆,x⁆ + ⁅⁅z,x⁆,y⁆ = 0
  rw [← lie_skew ⁅y,z⁆ x,leibniz_lie,← lie_skew z x,neg_lie,← lie_skew y ⁅x,z⁆]
  abel

theorem weight {C : C2 k L} (h : C ∈ binary T (LieAlgebra.ad k L))
    {t x y : L} (ht : t ∈ T) {a b : k} (hx : ⁅t,x⁆ = a • x) (hy : ⁅t,y⁆ = b • y) :
    ⁅t,C x y⁆ = (a+b) • C x y := by
  have g : ⁅t,C x y⁆ = C ⁅t,x⁆ y + C x ⁅t,y⁆ := (h.2 t ht).2 x y
  rw [g,hx,hy,map_smul,LinearMap.smul_apply,map_smul,add_smul]

end LieCharTwo.FilteredAction
