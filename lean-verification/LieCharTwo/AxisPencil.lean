import LieCharTwo.AxisData
import LieCharTwo.AxisCriterion

namespace LieCharTwo.AxisPencil

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionKernel SwitchAxis

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n} [IsAlgClosed k]
  (d : Chart p U Q) {i j : I} (ni : i ≠ 0) (u : Axis T (U i))

open AxisData AxisChart PencilTable

variable {t : Q} (h : SpecialForms.Data (G d ni u) i (N d ni u) (label d ni u) t)

include h in
theorem center : AxisCriterion.Pencil (G d ni u) (N d ni u i) := by
  obtain ⟨j,ij⟩ := PencilLocal.other _ ni
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  refine ⟨j,l,d.b.β i l / d.b.β i j,(d.b.β i j ^ 2)⁻¹,g,
    inv_ne_zero (pow_ne_zero _ (d.b.nz _ _ ij)),h.nd _ ij,?_⟩
  let c := coeff d ni u
  intro x y
  obtain ⟨a,rfl⟩ := (SpecialGrading.iso c d.S.directSum i).surjective x
  obtain ⟨b,rfl⟩ := (SpecialGrading.iso c d.S.directSum i).surjective y
  simp only [G, AxisData.W, N, c]
  rw [SpecialSection.intertwine d.regular d.b d.S.directSum (axis d ni u) d.res ni (coeff d ni u)]
  simp only [SpecialGrading.center]
  exact CentralRank.pencil d.G d.regular d.b g a b

include h in
theorem all (j : I) (nj : j ≠ 0) : AxisCriterion.Pencil (G d ni u) (N d ni u j) := by
  by_cases b : i = j
  · subst j; exact center d ni u h
  have ij : PencilTwist.Pair i j := ⟨ni,nj,b⟩
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  obtain ⟨c,n,f⟩ := h.pencil j l g
  exact ⟨i,l,_,c,(PencilPropagation.permute _ _ _ g).2.1,n,h.chart.nd j ij,f⟩

end LieCharTwo.AxisPencil
