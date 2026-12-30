import LieCharTwo.FiveFactors

namespace LieCharTwo.OddFiltration

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations FiveLayers FiveFactors

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

local notation "f" => F O Y₀ M₁ U₂

include p in
theorem laws : Laws S O Y₀ M₁ U₂ := by
  obtain ⟨a,b,c⟩ := OddLayers.sub G p
  exact ⟨(identify G p.internal p.data.torus).2.2,a,b,c,so,yy G p,yu G p,ym G p,
    us G p,uu G p,uo G p,mo G p,mm G p,um G p⟩

structure Filtered (g : ℤ → Submodule k L) : Prop where
  anti : Antitone g
  bracket : ∀ i j, Rel (g i) (g j) (g (i+j))
  dims : finrank k (Piece g (-2)) = 3 ∧ finrank k (Piece g (-1)) = 16 ∧ finrank k (Piece g 0) = 21 ∧
    finrank k (Piece g 1) = 16 ∧ finrank k (Piece g 2) = 3
  effective : ∀ x ∈ g 0, (∀ v ∈ g 1, ⁅x,v⁆ ∈ g 2) → x ∈ g 1
  generated : product (g (-1)) (g (-1)) ⊔ g (-1) = g (-2)
  top : g (-2) = ⊤
  bot : g 3 = ⊥

include p in
theorem filtration (h : product (⊤ : Submodule k L) ⊤ = ⊤) : Filtered f := by
  have a := laws G p
  obtain ⟨_,s,o⟩ := SpecialSizes.sizes G p.internal p.tor p.data.torus
  obtain ⟨m,y,u⟩ := OddLayers.sizes G p
  exact ⟨anti a,bracket a,FiveFactors.sizes a s o y m u,
    FiveFactors.faithful a (fun _ hx => (kernel G p hx).mpr),bottom a (odd_square G p h),rfl,rfl⟩

end LieCharTwo.OddFiltration
