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
  let E := SpecialGrading.iso c d.S.directSum i
  let B := form (AxisData.W d ni u) (G d ni u).χ i
  have pull (s : I) (a b : d.S.X i) : B s (E a) (E b) = form d.S.X d.G.χ i s a b :=
    SpecialGrading.center c d.S.directSum s a b
  intro x y
  obtain ⟨a,rfl⟩ := E.surjective x
  obtain ⟨b,rfl⟩ := E.surjective y
  have move : N d ni u i (E a) = E (PencilLocal.mainOp d.b i a) :=
    SpecialSection.intertwine d.regular d.b d.S.directSum (axis d ni u) d.res ni c a
  change B l (E a) (E b) = d.b.β i l / d.b.β i j * B j (E a) (E b) +
    (d.b.β i j ^ 2)⁻¹ * B j (N d ni u i (E a)) (E b)
  rw [move,pull,pull,pull]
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
