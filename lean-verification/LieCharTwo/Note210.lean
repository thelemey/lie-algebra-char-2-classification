import LieCharTwo.OddFiltration
import LieCharTwo.Note209

namespace LieCharTwo.Note210

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations FiveLayers FiveFactors OddFiltration

variable {k L : Type*} [Field k] [CharP k 2] [IsAlgClosed k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}


structure Result (i : I) (N : ∀ j, End k (W j)) (d : I → I → k) (t : L) (r : ∀ j, W j) : Prop where
  special : Note209.Result G i N d t
  layers : Layers G i N d t r
  onto : ∀ j, G.χ j t = 0 → j ≠ 0 → (M G N t) = ((eig t (1 : k))).map (LieAlgebra.ad k L (r j))
  stabilizer : ∀ x ∈ (eig t (0 : k)), x ∈ (Y G i t r) ↔ ∀ v ∈ (M G N t), ⁅x,v⁆ ∈ (M G N t)
  kernel : ∀ x ∈ (eig t (0 : k)), x ∈ (U G t r) ↔ ∀ v ∈ (M G N t), ⁅x,v⁆ = 0
  square : product (eig t (1 : k)) (eig t (1 : k)) = (eig t (0 : k))
  positive : product (M G N t) (M G N t) = (U G t r)
  filtered : Filtered (F (eig t (1 : k)) (Y G i t r) (M G N t) (U G t r))

theorem filtration (h : Regular G) (s : DirectSum.IsInternal W) (dim : finrank k (W 0) = 3)
    (gen : CentralGenerated.Generated W) (hi : i ≠ 0) :
    ∃ (V : I → Submodule k L) (H : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k) (t : L) (r : ∀ j, V j),
      H.sqr = G.sqr ∧ Result H i N d t r := by
  obtain ⟨V,H,N,d,t,e,q⟩ := Note209.note G h s dim gen hi
  obtain ⟨r,p⟩ := OddLayers.construct H q.data q.internal q.tor q.rank q.rule
  have a := OddRelations.perfect G h s gen
  exact ⟨V,H,N,d,t,r,e,q,p,fun _ hj nj => OddProducts.onto H p hj nj,
    fun _ hx => OddGlobal.stab H p hx,fun _ hx => OddGlobal.kernel H p hx,odd_square H p a,
    generate H p,OddFiltration.filtration H p a⟩

end LieCharTwo.Note210
