import LieCharTwo.FramePencil
import LieCharTwo.Note207
import LieCharTwo.Note211

namespace LieCharTwo.FrameReduction

open Module FanoDirections PencilSwitch PencilNormal CubicCriterion

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [LieAlgebra.IsSimple k L]
  (T : Frame k L 3) (self : T.SelfCentralizing) (d : finrank k T.H = 3) (full : T.Full 8)
  (pairs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b))

include self d in
theorem restricted : (envelope k L).toSubmodule = LinearMap.range (ad k L) := by
  apply Frame.restricted_of_central (S := T)
  intro D hD
  obtain ⟨x,_,e⟩ := FramePencil.central T self d D hD
  exact ⟨x,e⟩

include self d full pairs

theorem input : ∃ G : Grading T.X, Regular G ∧ DirectSum.IsInternal T.X ∧
    CentralGenerated.Generated T.X := by
  obtain ⟨G⟩ := FramePencil.grading T self d full (restricted T self d)
  exact ⟨G,FramePencil.regular T pairs G,T.directSum,FrameDiagonal.generated T⟩

variable [IsAlgClosed k]

/-- Note 207 directly for a simple algebra. The frame supplies the entire grading. -/
theorem square_zero : ∃ (G : Grading T.X) (h : Regular G) (b : Base (table G h))
    (D : LieDerivation k L L), (∀ x ∈ T.H, D x = 0) ∧ (∀ x : L, D (D x) = 0) ∧
    ∀ i j l, PencilLabels.Free i j l → (N b i j l)^2 = 0 ∧
      ∀ x : T.X i, D x = (N b i j l x : L) := by
  obtain ⟨G,h,s,_⟩ := input T self d full pairs
  exact ⟨G,h,Note207.note G h s⟩

/-- The filtration and its table are recovered for every nonzero marked weight. -/
theorem recover (i : I) (hi : i ≠ 0) :
    ∃ (G : Grading T.X) (_ : Regular G) (V : I → Submodule k L) (H : Grading V)
      (N : ∀ j, End k (V j)) (c : I → I → k) (t : L) (r : ∀ j, V j),
      H.sqr = G.sqr ∧ ∃ q : Note210.Result H i N c t r, Note211.Recovered H q.layers := by
  obtain ⟨G,h,s,g⟩ := input T self d full pairs
  exact ⟨G,h,Note211.note G h s d g hi⟩

end LieCharTwo.FrameReduction
