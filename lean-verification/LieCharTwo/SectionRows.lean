import LieCharTwo.SectionProjection
import LieCharTwo.SectionSimple
import LieCharTwo.SectionLines

namespace LieCharTwo.SectionRows

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)

open SectionProjection
variable [FiniteDimensional k L] [FiniteDimensional k Q]

include inj h in
theorem small (d : ∀ i, i ≠ 0 → finrank k (J T i) = 1) : finrank k Q = 58 := by
  obtain ⟨s,S,e,r,m,b⟩ := SectionSimple.section_frame U p inj f h
  letI : LieAlgebra.IsSimple k Q := s
  obtain ⟨q⟩ := make S r m b
  have t (i : I) (ni : i ≠ 0) : finrank k (J S i) = 1 := by
    have g := (bounds S q ni).1
    have l := image_rank (J T (U i)) f
    rw [d _ (SectionImage.nz U inj ni),← SectionProjection.brackets U p f h S e ni] at l
    omega
  obtain ⟨u,v⟩ := SectionLines.even q t (BinaryDiagonal.nz 0)
  rcases dichotomy q with a|a <;> omega

def Large := ∃ i : I, i ≠ 0 ∧ 2 ≤ finrank k ((J T (U i)).map (coords U p))

include inj h in
theorem large (g : Large U p) : finrank k Q = 59 := by
  obtain ⟨s,S,e,r,m,b⟩ := SectionSimple.section_frame U p inj f h
  letI : LieAlgebra.IsSimple k Q := s
  obtain ⟨q⟩ := make S r m b
  obtain ⟨i,n,g⟩ := g
  rw [← projected U p f h S e n] at g
  have t := (bounds S q n).2
  rcases dichotomy q with a|a <;> omega

include inj in
theorem dimensions :
    let Q := ((alg T U) ⧸ ideal U p)
    ((∀ i, i ≠ 0 → finrank k (J T i) = 1) → finrank k Q = 58) ∧
    (Large U p → finrank k Q = 59) := by
  obtain ⟨f,h⟩ := project U p
  exact ⟨small U p inj f h,large U p inj f h⟩

end LieCharTwo.SectionRows
