import LieCharTwo.GradedLabels

namespace LieCharTwo.GradedWedge

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels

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
variable (u v : range (N i))

noncomputable def cross (a : I) (u v : E) : L := ⁅V G p q a u,Z G p q (j.val+a) v⁆

include ha in
theorem weight : cross G p q j a u v ∈ W j.val := by
  have t := G.close _ _ _ (vwt G p q ha u) _ (wt G p q (odd G p.data j.property.2 ha rfl) v)
  rwa [add_left_comm,PencilSwitch.cancel,add_zero] at t

include ha in
theorem inside : cross G p q j a u v ∈ Y₀ := by
  have b : V G p q a u ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q ha u),ha])
  exact FiveLayers.swap (mo G p) _ b _ (OddAtlas.mem G p q _ v)

include ha in
theorem against (l : J G t) : ⁅high G p q l,cross G p q j a u v⁆ = ⁅Z G p q (l.val+a) u,Z G p q (j.val+a) v⁆ := by
  have e : ⁅high G p q l,Z G p q (j.val+a) v⁆ = 0 := um G p _ (high_mem G p q l) _ (OddAtlas.mem G p q _ v)
  rw [cross,leibniz_lie,e,lie_zero,add_zero,up G p q l ha]

include ha in
theorem coefficient (l m : J G t) (e : m.val = l.val+j.val) :
    ⁅high G p q l,cross G p q j a u v⁆ = B G p q m u v • high G p q m := by
  have t := positive G p q m (odd G p.data j.property.2 ha rfl) u v
  rw [show m.val+(j.val+a) = l.val+a by rw [e,add_assoc,← add_assoc j.val,PencilSwitch.cancel,zero_add]] at t
  rw [against G p q j ha,t]

include ha in
theorem action (w : E) : ⁅cross G p q j a u v,Z G p q a w⁆ =
    Z G p q (j.val+a) (B G p q j v w • u + B G p q j u w • v) := by
  have e := G.act _ (GradedPair.tor G p q ha u w) _ _ (wt G p q (odd G p.data j.property.2 ha rfl) v)
  rw [G.add _ (GradedPair.tor G p q ha u w),GradedPair.van G p q ha u w,add_zero,GradedForm.eval G p q j ha u w] at e
  unfold H at e
  rw [cross,lie_lie,positive G p q j ha,sub_eq_add_neg,lie_skew,lie_smul,
    ← lie_skew (V G p q a u),← neg_one_smul k,PencilTable.minus,one_smul,up G p q j ha,e,
    map_add,map_smul,map_smul]

end LieCharTwo.GradedWedge
