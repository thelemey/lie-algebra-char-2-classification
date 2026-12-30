import LieCharTwo.FourShift

namespace LieCharTwo.LayerSpan

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps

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

include h q in
theorem onOdd {V' : Type*} [AddCommGroup V'] [Module k V'] (f : L →ₗ[k] V') (m : ∀ x ∈ M₁, f x = 0)
    (n : ∀ a, G.χ a t = 1 → ∀ u, f (V G p q a u) = 0) : ∀ x ∈ O, f x = 0 := by
  suffices O ≤ ker f from fun x hx => mem_ker.mp (this hx)
  rw [(identify G p.internal p.data.torus).2.1,SpecialSizes.piece]
  apply iSup_le
  intro a x hx
  have v := OddLayers.val G p a.property
  obtain ⟨u,g,_⟩ := OddShifts.coordinates G p h q v hx
  have e := m _ g
  rw [map_sub,n _ v u,sub_zero] at e
  exact mem_ker.mpr e

include h q in
theorem onEven {V' : Type*} [AddCommGroup V'] [Module k V'] (f : L →ₗ[k] V') (m : ∀ x ∈ Y₀, f x = 0)
    (n : ∀ j, f (low G p q j) = 0) : ∀ x ∈ S, f x = 0 := by
  suffices S ≤ ker f from fun x hx => mem_ker.mp (this hx)
  rw [(identify G p.internal p.data.torus).1,SpecialSizes.piece]
  apply iSup_le
  rintro ⟨a,ha⟩ x hx
  change x ∈ W a at hx
  by_cases z : a = 0
  · subst a; exact mem_ker.mpr (m x (FourShift.tor G p hx))
  let j : J G t := ⟨a,z,ha⟩
  obtain ⟨b,e⟩ := GradedPair.axis G p q j hx
  have l : low G p q j ∈ W j.val := (W j.val).smul_mem _ (X j).property
  have g : x - b • low G p q j ∈ Y₀ := by
    apply (GradedForm.testY G p q j ((W j.val).sub_mem hx ((W j.val).smul_mem _ l))).mpr
    rw [lie_sub,lie_smul,e,OddShifts.dual G p h q j,sub_self]
  have d := m _ g
  rw [map_sub,map_smul,n,smul_zero,sub_zero] at d
  exact mem_ker.mpr d

end LieCharTwo.LayerSpan
