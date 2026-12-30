import LieCharTwo.OddMatrices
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

open OddMoves OddAtlas OddShifts

/-- All six shifts use the same maps on the eight weight spaces. -/
def Actions (p : Layers G i N d t r) : Prop :=
  ∃ (X : ∀ j : J G t, W j.val) (q : Atlas G p X),
    (∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t) ∧
    (∀ j, ⁅high G p q j,low G p q j⁆ = t) ∧
    (∀ a, G.χ a t = 1 →
      Function.Injective (Z G p q a) ∧ range (Z G p q a) = M G N t ⊓ W a ∧
      (∀ x ∈ W a, ∃! u, x - V G p q a u ∈ M G N t) ∧
      ∀ j : J G t, ∀ u, ⁅high G p q j,V G p q a u⁆ = Z G p q (j.val+a) u ∧
        ⁅low G p q j,Z G p q a u⁆ - V G p q (j.val+a) u ∈ M G N t) ∧
    ∀ b, G.χ b t = 0 → ∀ y ∈ Y G i t r, y ∈ W b →
      ∃ A : End k (range (N i)), ∀ a, G.χ a t = 1 →
        OddMatrices.Plus G p q y b a A ∧ OddMatrices.Minus G p q y b a A

theorem actions (p : Layers G i N d t r) : Actions G p := by
  obtain ⟨X,h⟩ := OddMoves.dual G p
  obtain ⟨q⟩ := OddAtlas.exists_atlas G p h
  exact ⟨X,q,h,OddShifts.dual G p h q,fun a ha =>
    ⟨OddAtlas.inj G p q a,OddAtlas.onto G p q ha,fun _ hx => OddShifts.coordinates G p h q ha hx,
      fun j u => ⟨OddShifts.up G p q j ha u,OddShifts.down G p h q j ha u⟩⟩,
    fun _ hb _ hy hw => OddMatrices.common G p h q hb hy hw⟩

theorem note (h : Regular G) (s : DirectSum.IsInternal W) (dim : finrank k (W 0) = 3)
    (gen : CentralGenerated.Generated W) (hi : i ≠ 0) :
    ∃ (V : I → Submodule k L) (H : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k) (t : L) (r : ∀ j, V j),
      H.sqr = G.sqr ∧ ∃ q : Result H i N d t r, Actions H q.layers := by
  obtain ⟨V,H,N,d,t,r,e,q⟩ := filtration G h s dim gen hi
  exact ⟨V,H,N,d,t,r,e,q,actions H q.layers⟩

end LieCharTwo.Note210
