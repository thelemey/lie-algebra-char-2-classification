import LieCharTwo.FourExact
import LieCharTwo.TwoExact

namespace LieCharTwo.FilteredIso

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

variable (l : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w)
  (gen : product (eig t (1 : k)) (eig t (1 : k)) = eig t (0 : k)) (ne : j.val ≠ l.val)

set_option maxHeartbeats 1500000

include gen h ha ne T in
theorem comparison [IsAlgClosed k] {D : C2 k L} (b : Law (W 0) A D)
    (e : two (flag (laws G p)) 1 (D-A)) (s : Q G p q j l w a D = Q G p q j l w a A) :
    ∃ U : L ≃ₗ[k] L, (∀ t ∈ W 0, U t = t) ∧ ∀ x y, U ⁅x,y⁆ = D (U x) (U y) := by
  obtain ⟨r,o,d⟩ := FilteredLayers.first G p b e
  have c : TwoCycle.Closed (laws G p) (W 0) (D-A) := ⟨r,o,d⟩
  apply FourExact.comparison G p gen b e
  exact TwoExact.exact_of_zero G p h q j ha c l T gen ne (by rw [map_sub,s,sub_self])

variable {L' : Type*} [LieRing L'] [LieAlgebra k L']

def pull (U : L ≃ₗ[k] L') : C2 k L :=
  LinearMap.mk₂ k (fun x y => U.symm ⁅U x,U y⁆)
    (by intros; rw [map_add,add_lie,map_add]) (by intros; rw [map_smul,smul_lie,map_smul])
    (by intros; rw [map_add,lie_add,map_add]) (by intros; rw [map_smul,lie_smul,map_smul])

theorem law (U : L ≃ₗ[k] L') (e : ∀ t ∈ W 0, ∀ x, U ⁅t,x⁆ = ⁅U t,U x⁆) : Law (W 0) A (pull U) := by
  have h (x y : L) : pull U x y = U.symm ⁅U x,U y⁆ := rfl
  refine ⟨fun x => ?_,?_,fun t ht x => ?_⟩
  · rw [h,lie_self,map_zero]
  · funext x y z
    change insertions (pull U) (pull U) x y z = 0
    rw [cyclic,h,h,h,h,h,h,U.apply_symm_apply,U.apply_symm_apply,U.apply_symm_apply,
      ← map_add,← map_add]
    have a : ⁅⁅U x,U y⁆,U z⁆ + ⁅⁅U y,U z⁆,U x⁆ + ⁅⁅U z,U x⁆,U y⁆ = 0 := by
      rw [← lie_skew ⁅U y,U z⁆ (U x),leibniz_lie,← lie_skew (U z) (U x),neg_lie,← lie_skew (U y) ⁅U x,U z⁆]
      abel
    rw [a,map_zero]
  rw [h,← e _ ht,U.symm_apply_apply] <;> rfl

include gen h ha ne T in
theorem match_laws [IsAlgClosed k] (U : L ≃ₗ[k] L') (u : ∀ t ∈ W 0, ∀ x, U ⁅t,x⁆ = ⁅U t,U x⁆)
    (e : two (flag (laws G p)) 1 (pull U-A)) (s : Q G p q j l w a (pull U) = Q G p q j l w a A) :
    ∃ V : L ≃ₗ[k] L', (∀ t ∈ W 0, V t = U t) ∧ ∀ x y, V ⁅x,y⁆ = ⁅V x,V y⁆ := by
  obtain ⟨g,b,r⟩ := comparison G p h q j ha l T gen ne (law U u) e s
  refine ⟨g.trans U,fun t ht => congrArg U (b _ ht),fun x y => ?_⟩
  change U (g ⁅x,y⁆) = ⁅U (g x),U (g y)⁆
  rw [r]
  exact U.apply_symm_apply _

end LieCharTwo.FilteredIso
