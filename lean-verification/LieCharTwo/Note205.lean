import LieCharTwo.SpinReduction
import LieCharTwo.Note204

namespace LieCharTwo.Note205

open Module FullEight DualAxes Note204

variable {k L R : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem input (h : Branch k L) : ∃ T : Frame k L 3, ∃ p : Data T, Nonempty (Axes p) := by
  obtain ⟨s,T,e,d,f,g⟩ := h
  letI : LieAlgebra.IsSimple k L := s
  obtain ⟨p⟩ := FullEight.make T e f g
  obtain ⟨i,n⟩ := exists_ne (0 : FanoDirections.I)
  obtain ⟨j,a⟩ := PencilLocal.other _ n
  obtain ⟨z,_⟩ := DualAxes.make p d a
  exact ⟨T,p,⟨z⟩⟩

theorem unique (h : Branch k L) (g : Branch k R) : Nonempty (L ≃ₗ⁅k⁆ R) := by
  obtain ⟨_,_,⟨z⟩⟩ := input h
  obtain ⟨_,_,⟨t⟩⟩ := input g
  exact SpinReduction.unique z t

theorem classify (h : Branch k L) (z : k) (hz : z^3 = z+1) :
    letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    Nonempty (L ≃ₗ⁅k⁆ SpinCut58.ideal z hz) := by
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  exact unique h (Note204.model z hz).2.2

theorem note (h : Branch k L) : finrank k L = 58 ∧ HasRank k L 3 ∧
    ∃ (z : k) (hz : z^3 = z+1),
      letI := SpinLie58.ring z hz
      letI := SpinLie58.algebra z hz
      Nonempty (L ≃ₗ⁅k⁆ SpinCut58.ideal z hz) := by
  obtain ⟨z,hz⟩ := CubicTorus.root k
  obtain ⟨T,p,⟨b⟩⟩ := input h
  refine ⟨?_,Note204.rank h,z,hz,classify h z hz⟩
  rw [T.dim_full p.full,b.dim]; decide

end LieCharTwo.Note205
