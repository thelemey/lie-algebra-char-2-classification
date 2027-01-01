import LieCharTwo.AxisData

namespace LieCharTwo.AxisMap

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionKernel SwitchAxis

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n} [IsAlgClosed k]
  (d : Chart p U Q) {i j : I} (ni : i ≠ 0) (u : Axis T (U i))

open SwitchFrame

variable (same : SectionCut.H T U = T.H)

include same in
theorem sectors (j : I) : W T U j = T.X (U j) := by
  by_cases z : j = 0
  · rw [z,map_zero,origin,same]; rfl
  exact root T U z

include same in
theorem sub (j : I) : T.X (U j) ≤ space T U := by
  rw [← sectors same j]; exact part T U _

include same in
theorem inside (j : I) : (frame u).X (U j) ≤ space T U := by
  rw [SwitchFrame.weight u]
  rintro _ ⟨x,m,rfl⟩
  rw [SwitchAxis.value u m]
  exact (space T U).add_mem ((space T U).smul_mem _ (sub same j m))
    ((alg T U).lie_mem (sub same i u.wt) (sub same j m))

include same in
theorem transport (j : I) {x : L} (m : x ∈ T.X (U j)) :
    SpecialShift.transform (AxisChart.coeff d ni u) j (d.f x) = d.f (F u x) := by
  rw [SpecialShift.value,SwitchAxis.value u m,map_add,map_smul,
    d.image.lie _ (sub same _ u.wt) _ (sub same _ m)]
  rfl

include same in
theorem image (j : I) : AxisData.W d ni u j = ((frame u).X (U j)).map d.f := by
  rw [SwitchFrame.weight u]
  have e : d.S.X j = (T.X (U j)).map d.f := by rw [d.wt,SectionImage.R,sectors same]
  apply SetLike.ext
  intro x
  constructor
  · intro l
    obtain ⟨y,r,w⟩ := SpecialGrading.lift (AxisChart.coeff d ni u) d.S.directSum l
    rw [e] at r
    obtain ⟨z,m,rfl⟩ := r
    exact ⟨_,⟨z,m,rfl⟩,(transport d ni u same j m).symm.trans w⟩
  rintro ⟨_,⟨z,m,rfl⟩,rfl⟩
  rw [← transport d ni u same j m]
  exact SpecialGrading.mem (AxisChart.coeff d ni u) d.S.directSum
    (show d.f z ∈ d.S.X j by rw [e]; exact ⟨_,m,rfl⟩)

include same in
theorem dimension (h : finrank k T.H = 3) : finrank k d.S.H = 3 := by
  have t := SectionCenter.count U p d.f d.image
  rw [d.zero,finrank_bot,add_zero,same,h] at t
  rw [SectionChart.torus d,same,t]

end LieCharTwo.AxisMap
