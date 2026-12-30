import LieCharTwo.TwoKernel
import LieCharTwo.TwoSolve

namespace LieCharTwo.TwoExact

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords SymplecticSix GradedRep GradedTable

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}

local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

variable (q : Atlas G p X) (j : J G t) (ha : G.χ a t = 1)

local notation "E" => range (N i)

local notation "A" => (LieAlgebra.ad k L : C2 k L)
local notation "s₁" => high G p q
local notation "x₁" => low G p q
local notation "Z₁" => Z G p q
local notation "V₁" => V G p q

variable {C : C2 k L} (c : TwoCycle.Closed (laws G p) (W 0) C)
  (l m : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w)

local notation "β" => B G p q j
local notation "τ" => SymplecticFour.tau β f
local notation "π₁" => coord G p q

include c h ha T in
theorem exact_of_zero (gen : product O O = S) (ne : j.val ≠ l.val) (zero : Q G p q j l w a C = 0) :
    TwoGauge.Exact (laws G p) (W 0) C := by
  have o : two (flag (laws G p)) 0 A := by
    intro i j x hx y hy; rw [add_zero]; exact FiveLayers.bracket (laws G p) i j x hx y hy
  obtain ⟨g,b,u,z⟩ := TwoSolve.eliminate G p h q j ha c l T ne zero
  apply TwoGauge.combine _ b u
  have d := TwoGauge.correct _ c o b u
  obtain ⟨g',b',u',r₁,r₂⟩ := TwoResidual.erase G p h q j d T z
  apply TwoGauge.combine _ b' u'
  have e := TwoGauge.correct _ d o b' u'
  exact TwoGauge.exact_of_high _ (TwoKernel.raise G p h q j e T (TwoCheck.reduced G p h q e r₁ r₂) gen)

include c h ha T in
theorem criterion (gen : product O O = S) (ne : j.val ≠ l.val) :
    Q G p q j l w a C = 0 ↔ TwoGauge.Exact (laws G p) (W 0) C := by
  refine ⟨exact_of_zero G p h q j ha c l T gen ne,?_⟩
  rintro ⟨g,b,u,e⟩
  exact FirstBoundary.descends G p h q j ha b u T.label l c.rel e

end LieCharTwo.TwoExact
