import LieCharTwo.WeightDilation
import LieCharTwo.LayerDilation
import LieCharTwo.LayerSpan

namespace LieCharTwo.ScaleLayers

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords TwoBlocks WeightDilation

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

variable (c : k)
local notation "u₀" => WeightDilation.scale G p q c

set_option maxHeartbeats 1500000

theorem middle (x : L) (hx : x ∈ Y₀) : u₀ x - x ∈ U₂ := by
  rw [WeightDilation.scale,LinearMap.add_apply,one_apply_eq_self,add_sub_cancel_right]
  apply TwoBlocks.on_block G p (delta G p q c) _ x hx
  intro a ha y hy m
  by_cases z : a = 0
  · subst a; rw [WeightDilation.zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  let j : J G t := ⟨a,z,ha⟩
  rw [show delta G p q c a = _ from WeightDilation.even G p q j c]
  exact even_mid G p q j c hy m

theorem positive (x : L) (hx : x ∈ M₁) : u₀ x = c • x := by
  have g : total G p (delta G p q c) x = (c-1) • x := by
    let D := total G p (delta G p q c) - (c-1) • (1 : End k L)
    suffices M₁ ≤ ker D from sub_eq_zero.mp (mem_ker.mp (this hx))
    apply WeightBlocks.all
    intro a ha y hy
    apply mem_ker.mpr
    change total G p (delta G p q c) (y : L) - (c-1) • (y : L) = 0
    rw [on_weight G p _ y.property,WeightDilation.odd G p q (OddLayers.val G p ha),odd_eval,
      TwoCoords.kill G p q a _ (Submodule.mem_sup_right (WeightBlocks.inside ha y hy)),
      map_zero,smul_zero,add_zero,sub_self]
  rw [WeightDilation.scale,LinearMap.add_apply,g,one_apply_eq_self,sub_smul,one_smul,sub_add_cancel]

include h in
theorem top (x : L) (hx : x ∈ U₂) : u₀ x = c^2 • x := by
  let D := u₀ - c^2 • (1 : End k L)
  suffices U₂ ≤ ker D from sub_eq_zero.mp (mem_ker.mp (this hx))
  apply WeightBlocks.all
  intro a ha y hy
  obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp hy
  rw [← e,Submodule.coe_smul_of_tower]
  apply Submodule.smul_mem
  by_cases z : a = 0
  · subst a; rw [p.zero,Submodule.coe_zero]; exact Submodule.zero_mem _
  let j : J G t := ⟨a,z,ha⟩
  apply (Submodule.smul_mem_iff _ (q.nz j)).mp
  exact mem_ker.mpr (sub_eq_zero.mpr (on_high G p h q j c))

include h in
theorem leading : LieCharTwo.Dilation.Leading (flag (laws G p)) c u₀ := by
  apply LayerDilation.leading _ _ _ _ _ (middle G p q c) (positive G p q c) (top G p h q c)
  · intro x hx
    let R := (Y₀).mkQ
    let f := R.comp (u₀ - (c^2)⁻¹ • (1 : End k L))
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change f x = 0
    apply LayerSpan.onEven G p h q f _ _ x hx
    · intro y hy
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change u₀ y - (c^2)⁻¹ • y ∈ Y₀
      have g := (Y₀).add_mem ((laws G p).uy (middle G p q c y hy)) hy
      rw [sub_add_cancel] at g
      exact (Y₀).sub_mem g ((Y₀).smul_mem _ hy)
    intro l
    change R (u₀ (x₁ l) - (c^2)⁻¹ • x₁ l) = 0
    rw [on_low G p h q l,sub_self,map_zero]
  intro x hx
  let R := (M₁).mkQ
  let f := R.comp (u₀ - c⁻¹ • (1 : End k L))
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change f x = 0
  apply LayerSpan.onOdd G p h q f _ _ x hx
  · intro y hy
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change u₀ y - c⁻¹ • y ∈ M₁
    rw [positive G p q c y hy]
    exact (M₁).sub_mem ((M₁).smul_mem _ hy) ((M₁).smul_mem _ hy)
  intro a ha v
  change R (u₀ (V₁ a v) - c⁻¹ • V₁ a v) = 0
  rw [on_v G p q ha,sub_self,map_zero]

end LieCharTwo.ScaleLayers
