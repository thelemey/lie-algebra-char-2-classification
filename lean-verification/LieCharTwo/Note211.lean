import LieCharTwo.GradedTable
import LieCharTwo.Note210

namespace LieCharTwo.Note211

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddAtlas OddShifts GradedTable

variable {k L : Type*} [Field k] [CharP k 2] [IsAlgClosed k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}


/-- A single atlas gives every shift and the reconstructed table.
The reference even index may be chosen after the atlas. -/
def Recovered (p : Layers G i N d t r) : Prop :=
  ∃ (X : ∀ j : J G t, W j.val) (q : Atlas G p X),
    (∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t) ∧
    (∀ j, ⁅high G p q j,low G p q j⁆ = t) ∧
    (∀ a, G.χ a t = 1 →
      Function.Injective (Z G p q a) ∧ range (Z G p q a) = M G N t ⊓ W a ∧
      (∀ x ∈ W a, ∃! u, x - V G p q a u ∈ M G N t) ∧
      ∀ j : J G t, ∀ u, ⁅high G p q j,V G p q a u⁆ = Z G p q (j.val+a) u ∧
        ⁅low G p q j,Z G p q a u⁆ - V G p q (j.val+a) u ∈ M G N t) ∧
    ∀ j : J G t, ∃ f w, Table G p q j f w

omit [IsAlgClosed k] in
theorem recover (p : Layers G i N d t r) (a : Note210.Actions G p) : Recovered G p := by
  obtain ⟨X,q,h,u,v,_⟩ := a
  exact ⟨X,q,h,u,v,GradedTable.exists_table G p h q⟩

theorem note (h : Regular G) (s : DirectSum.IsInternal W) (dim : finrank k (W 0) = 3)
    (gen : CentralGenerated.Generated W) (hi : i ≠ 0) :
    ∃ (V : I → Submodule k L) (H : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k) (t : L) (r : ∀ j, V j),
      H.sqr = G.sqr ∧ ∃ q : Note210.Result H i N d t r, Recovered H q.layers := by
  obtain ⟨V,H,N,d,t,r,e,q,a⟩ := Note210.note G h s dim gen hi
  exact ⟨V,H,N,d,t,r,e,q,recover H q.layers a⟩

end LieCharTwo.Note211
