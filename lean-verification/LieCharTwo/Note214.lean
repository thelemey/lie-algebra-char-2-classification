import LieCharTwo.RechartFamily
import LieCharTwo.FrameReduction
import LieCharTwo.Note212

namespace LieCharTwo.Note214

open Module CubicCriterion

variable {k L R : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]

/-- Hypotheses of the 59-dimensional branch. The rank bound follows from
self-centralization, and the dimension of L is a conclusion. -/
def Branch (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] : Prop :=
  LieAlgebra.IsSimple k L ∧ ∃ T : Frame k L 3, T.SelfCentralizing ∧ finrank k T.H = 3 ∧ T.Full 8 ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b)

omit [IsAlgClosed k] in
theorem recover (b : Branch k L) : Note212.Model k L := by
  obtain ⟨s,T,self,d,full,pairs⟩ := b
  letI : LieAlgebra.IsSimple k L := s
  obtain ⟨G,h,u,_⟩ := FrameReduction.input T self d full pairs
  refine ⟨?_,s,FrameReduction.restricted T self d,T,self,d,full,pairs⟩
  rw [Note208.total G u]
  have t : finrank k (T.X 0) = 3 := d
  rw [t]
  decide +kernel

theorem unique (b : Branch k L) (c : Branch k R) : Nonempty (L ≃ₗ⁅k⁆ R) := by
  obtain ⟨s,T,self,d,full,pairs⟩ := b
  obtain ⟨r,U,v,e,f,q⟩ := c
  letI : LieAlgebra.IsSimple k L := s
  letI : LieAlgebra.IsSimple k R := r
  obtain ⟨G,h,u,g⟩ := FrameReduction.input T self d full pairs
  obtain ⟨H,a,w,t⟩ := FrameReduction.input U v e f q
  exact RechartFamily.unique h u a w d g e t

omit [IsAlgClosed k] in
theorem branch (m : Note212.Model k L) : Branch k L := ⟨m.2.1,m.2.2.2⟩

theorem classify (b : Branch k L) (z : k) (hz : z^3 = z+1) :
    letI := ModelLie59.ring z hz
    letI := ModelLie59.algebra z hz
    Nonempty (L ≃ₗ⁅k⁆ (SparseEight.I → k)) := by
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  exact unique b (branch (Note212.model z hz))

theorem note (b : Branch k L) : finrank k L = 59 ∧ HasRank k L 3 ∧
    (envelope k L).toSubmodule = LinearMap.range (ad k L) ∧
    ∃ (z : k) (hz : z^3 = z+1),
      letI := ModelLie59.ring z hz
      letI := ModelLie59.algebra z hz
      Nonempty (L ≃ₗ⁅k⁆ (SparseEight.I → k)) := by
  have m := recover b
  obtain ⟨z,hz⟩ := CubicTorus.root k
  exact ⟨m.1,Note212.rank m,m.2.2.1,z,hz,classify b z hz⟩

end LieCharTwo.Note214
