import LieCharTwo.ScaleLayers
import LieCharTwo.FilteredIso

namespace LieCharTwo.ScaleForm

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords GradedTable FilteredIso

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

variable {c : k} (nc : c ≠ 0) {U : L ≃ₗ[k] L} (e : U.toLinearMap = WeightDilation.scale G p q c)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

include e in
theorem apply (v : L) : U v = WeightDilation.scale G p q c v := DFunLike.congr_fun e v

include e nc h ha in
theorem slot_scale : slot G p q j a (pull U) = (c^2)⁻¹ • slot G p q j a A := by
  funext u
  let y := ⁅x₁ j,V₁ a u⁆
  have b := OddNeighbors.odd G p.data j.property.2 ha rfl
  have hw : y ∈ W (j.val+a) := G.close _ _ _ (low_wt G p q j) _ (vwt G p q ha u)
  obtain ⟨v,hv,_⟩ := OddShifts.coordinates G p h q b hw
  let m := y - V₁ (j.val+a) v
  have hm : m ∈ M₁ := hv
  have hmw : m ∈ W (j.val+a) := (W _).sub_mem hw (vwt G p q b v)
  have g : ⁅m,Z₁ (j.val+a) u⁆ = 0 := GradedForm.same G p hm (OddAtlas.mem G p q _ _) hmw (OddAtlas.wt G p q b u)
  have t : ⁅y,Z₁ (j.val+a) u⁆ = ⁅V₁ (j.val+a) v,Z₁ (j.val+a) u⁆ := by
    unfold m at g
    rwa [sub_lie,sub_eq_zero] at g
  have z : pull U (x₁ j) (V₁ a u) =
      (c^2)⁻¹ • V₁ (j.val+a) v + (c^2)⁻¹ • c⁻¹ • c⁻¹ • m := by
    apply U.injective
    rw [show U (pull U (x₁ j) (V₁ a u)) = ⁅U (x₁ j),U (V₁ a u)⁆ from U.apply_symm_apply _,
      map_add,map_smul,map_smul,map_smul,map_smul,apply G p q e,apply G p q e,apply G p q e,apply G p q e,
      WeightDilation.on_low G p h q j,WeightDilation.on_v G p q ha,WeightDilation.on_v G p q b,
      ScaleLayers.positive G p q c _ hm,inv_smul_smul₀ nc,smul_lie,lie_smul,← smul_add,← smul_add,
      show V₁ (j.val+a) v + m = y by unfold m; abel]
  change G.χ j.val ⁅pull U (x₁ j) (V₁ a u),Z₁ (j.val+a) u⁆ = (c^2)⁻¹ • G.χ j.val ⁅y,Z₁ (j.val+a) u⁆
  rw [z,add_lie,smul_lie,smul_lie,smul_lie,smul_lie,g,smul_zero,smul_zero,smul_zero,add_zero,map_smul,t]

include h ha nc in
theorem cycle (l : J G t) (w : L) :
    ∃ C, TwoCycle.Closed (laws G p) (W 0) C ∧
      Q G p q j l w a C = ((c^2)⁻¹-1) • Q G p q j l w a A := by
  have d := ScaleLayers.leading G p h q c
  obtain ⟨U,e⟩ := LieCharTwo.Dilation.equiv nc d
  have b : Law (W 0) A (pull U) := FilteredIso.law U (by
    intro z hz x
    simp only [apply G p q e]
    exact WeightDilation.action G p q c z hz x)
  have a : two (flag (laws G p)) 1 (pull U-A) :=
    LieCharTwo.Dilation.bracket nc d (FilteredLayers.order G p) (by
      intro x y
      rw [← e]
      exact U.apply_symm_apply _)
  obtain ⟨r,o,t⟩ := FilteredLayers.first G p b a
  refine ⟨pull U-A,⟨r,o,t⟩,?_⟩
  rw [map_sub,sub_smul,one_smul,Q,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,slot_scale G p h q j ha nc e,slot_scale G p h q l ha nc e,
    smul_comm (G.χ l.val w)⁻¹ (c^2)⁻¹,smul_add]

variable (l : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w) (ne : j.val ≠ l.val)

include h ha T ne in
theorem polar : ∃ z : k, ∀ u v,
    FirstPolar.pol (Q G p q j l w a A) u v = z * B G p q j u v := by
  let c := G.χ l.val w
  obtain ⟨n,d,_⟩ := GradedLabels.parameter G p q j T.label l ne
  have nc : (c^2)⁻¹-1 ≠ 0 := by
    intro r
    have g : c^2 = 1 := inv_eq_one.mp (sub_eq_zero.mp r)
    have z : (c-1)^2 = 0 := by
      rw [sub_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_mul,
        sub_zero,g,one_pow,PencilElimination.twice (k := k)]
    exact d (sub_eq_zero.mp (sq_eq_zero_iff.mp z))
  obtain ⟨C,b,r⟩ := cycle G p h q j ha n l w
  obtain ⟨z,pz⟩ := TwoGrid.polar G p h q j ha b l T ne
  refine ⟨((c^2)⁻¹-1)⁻¹*z,fun u v => ?_⟩
  have g := pz u v
  rw [r,FirstPolar.scale] at g
  rw [mul_assoc,← g,inv_mul_cancel_left₀ nc]

end LieCharTwo.ScaleForm
