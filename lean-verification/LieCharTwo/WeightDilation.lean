import LieCharTwo.TwoBlocks

namespace LieCharTwo.WeightDilation

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords TwoBlocks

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

noncomputable def evenDelta : End k L :=
  ((c^2)⁻¹-1) • (((G.χ i).comp (A (s₁ j))).smulRight (x₁ j)) +
    (c^2-1) • (((G.χ i).comp (A (x₁ j))).smulRight (s₁ j))

theorem even_eval (x : L) : evenDelta G p q j c x =
    ((c^2)⁻¹-1) • (G.χ i ⁅s₁ j,x⁆ • x₁ j) + (c^2-1) • (G.χ i ⁅x₁ j,x⁆ • s₁ j) := rfl

theorem even_wt (x : L) : evenDelta G p q j c x ∈ W j.val := by
  rw [even_eval]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (low_wt G p q j)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (high_wt G p q j)))

theorem even_mid (hx : x ∈ W j.val) (hy : x ∈ Y₀) : evenDelta G p q j c x ∈ U₂ := by
  rw [even_eval,(GradedForm.testY G p q j hx).mp hy,map_zero,zero_smul,smul_zero,zero_add]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (high_mem G p q j))

include h in
theorem even_low : evenDelta G p q j c (x₁ j) = ((c^2)⁻¹-1) • x₁ j := by
  rw [even_eval,OddShifts.dual G p h,p.data.torus.2.1,one_smul,lie_self,map_zero,zero_smul,smul_zero,add_zero]

include h in
theorem even_top : evenDelta G p q j c (s₁ j) = (c^2-1) • s₁ j := by
  rw [even_eval,lie_self,map_zero,zero_smul,smul_zero,zero_add,← lie_skew (x₁ j),OddShifts.dual G p h,
    map_neg,p.data.torus.2.1,PencilTable.minus,one_smul]

noncomputable def oddDelta (a : I) : End k L :=
  (c-1) • (1 : End k L) + (c⁻¹-c) • ((V₁ a).comp (coord G p q a))

theorem odd_eval (a : I) (x : L) :
    oddDelta G p q c a x = (c-1) • x + (c⁻¹-c) • V₁ a (coord G p q a x) := rfl

include ha in
theorem odd_wt (hx : x ∈ W a) : oddDelta G p q c a x ∈ W a := by
  rw [odd_eval]
  exact (W a).add_mem ((W a).smul_mem _ hx) ((W a).smul_mem _ (vwt G p q ha _))

open scoped Classical

noncomputable def delta (a : I) : End k L :=
  if e : a ≠ 0 ∧ G.χ a t = 0 then evenDelta G p q ⟨a,e⟩ c else
  if G.χ a t = 1 then oddDelta G p q c a else 0

theorem zero : delta G p q c 0 = 0 := by simp [delta,SpecialSizes.zero G p.data.torus]

theorem even : delta G p q c j.val = evenDelta G p q j c := by simp [delta,j.property.1,j.property.2]

include ha in
theorem odd : delta G p q c a = oddDelta G p q c a := by simp [delta,ha]

noncomputable def scale : End k L := total G p (delta G p q c) + 1

set_option maxHeartbeats 1500000

theorem toral : total G p (delta G p q c) ∈ unary (W 0) A := by
  apply TwoBlocks.relative
  · intro x _; rw [zero,LinearMap.zero_apply]
  intro a x hx
  rcases SpecialSizes.values G p.data.torus a with e|e
  · by_cases z : a = 0
    · subst a; rw [zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
    rw [show delta G p q c a = _ from even G p q ⟨a,z,e⟩ c]
    exact even_wt G p q ⟨a,z,e⟩ c x
  rw [odd G p q e c]
  exact odd_wt G p q e c hx

theorem on_torus (x : L) (hx : x ∈ W 0) : scale G p q c x = x := by
  rw [scale,LinearMap.add_apply,(toral G p q c x hx).1,zero_add,one_apply_eq_self]

theorem action (z : L) (hz : z ∈ W 0) (x : L) :
    scale G p q c ⁅z,x⁆ = ⁅scale G p q c z,scale G p q c x⁆ := by
  rw [on_torus G p q c z hz,scale,LinearMap.add_apply,LinearMap.add_apply,one_apply_eq_self,
    one_apply_eq_self,lie_add]
  exact congrArg (fun y => y + ⁅z,x⁆) ((toral G p q c z hz).2 x)

include h in
theorem on_low : scale G p q c (x₁ j) = (c^2)⁻¹ • x₁ j := by
  rw [scale,LinearMap.add_apply,on_weight G p _ (low_wt G p q j),even G p q j,
    even_low G p h q j,one_apply_eq_self,sub_smul,one_smul,sub_add_cancel]

include h in
theorem on_high : scale G p q c (s₁ j) = c^2 • s₁ j := by
  rw [scale,LinearMap.add_apply,on_weight G p _ (high_wt G p q j),even G p q j,
    even_top G p h q j,one_apply_eq_self,sub_smul,one_smul,sub_add_cancel]

include ha in
theorem on_v (u : E) : scale G p q c (V₁ a u) = c⁻¹ • V₁ a u := by
  rw [scale,LinearMap.add_apply,on_weight G p _ (vwt G p q ha u),odd G p q ha,
    odd_eval,TwoCoords.left G p q ha,← add_smul,one_apply_eq_self,
    show c-1+(c⁻¹-c) = c⁻¹-1 by abel,sub_smul,one_smul,sub_add_cancel]

end LieCharTwo.WeightDilation
