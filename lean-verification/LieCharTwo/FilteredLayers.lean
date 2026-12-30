import LieCharTwo.FilteredCriterion
import LieCharTwo.FilteredAction
import LieCharTwo.FilteredTorus
import LieCharTwo.OddFiltration

namespace LieCharTwo.FilteredLayers

open Module FanoDirections PencilSwitch OddLayers OddFiltration FilteredTorus FilteredOrder
  RelativeMaps FilteredSix FilteredLift Corrections

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j} (p : Layers G i N d t r)

local notation "P" => flag (laws G p)
local notation "A" => (LieAlgebra.ad k L : C2 k L)

theorem order : two P 0 A := by
  intro i j x hx y hy
  rw [add_zero]
  exact FiveLayers.bracket (laws G p) i j x hx y hy

theorem parity : Degree P (A t) := by
  apply FilteredTorus.degree
  · intro x hx
    change ⁅t,x⁆ = 0
    rw [SpecialSizes.mem.mp hx,zero_smul]
  intro x hx
  change ⁅t,x⁆ = x
  rw [SpecialSizes.mem.mp hx,one_smul]

theorem top : Faithful P A :=
  FilteredTorus.faithful (laws G p) (fun _ hx h => OddGlobal.exact_action G p hx h)

theorem six : ExactAt P A (unary (W 0) A) (binary (W 0) A) 6 :=
  exact_six (top G p) _ _

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem first {B : C2 k L} (b : Law (W 0) A B) (h : two P 1 (B-A)) : B-A ∈ binary (W 0) A ∧ two P 2 (B-A) ∧ three P 3 (d2 A (B-A)) :=
  FilteredCriterion.first (p := P) (A := A) (B := B) (t := t) (T := W 0)
    (D := fun x => A x) (FilteredAction.law (W 0)) b (order G p) h p.data.torus.1 (parity G p)

theorem comparison {B : C2 k L} (b : Law (W 0) A B) (h : two P 1 (B-A))
    (four : ExactAt P A (unary (W 0) A) (binary (W 0) A) 4)
    (match2 : ∃ f ∈ unary (W 0) A, one P 2 f ∧ two P 3 (B-A + d1 A f)) :
    ∃ U : L ≃ₗ[k] L, (∀ t ∈ W 0, U t = t) ∧ ∀ x y, U ⁅x,y⁆ = B (U x) (U y) :=
  FilteredCriterion.comparison (p := P) (A := A) (B := B) (t := t) (T := W 0)
    (D := fun x => A x) (FilteredAction.law (W 0)) b (order G p) h
    p.data.torus.1 (parity G p) (top G p) four match2

end LieCharTwo.FilteredLayers
