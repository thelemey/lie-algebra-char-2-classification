import LieCharTwo.AxisSpecial
import LieCharTwo.SectionKernel
import LieCharTwo.SpecialPoint

namespace LieCharTwo.AxisChart

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionKernel SwitchAxis

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n} [IsAlgClosed k]
  (d : Chart p U Q) {i j : I} (ni : i ≠ 0) (u : Axis T (U i))

noncomputable def axis : d.S.X i := ⟨d.f u.v,on_root d ni u.wt⟩

theorem scalar (j : I) : d.G.χ j (d.G.sqr (axis d ni u)) = u.c (U j) ^ 2 + u.c (U j) := by
  by_cases z : j = 0
  · subst j
    have e := d.G.add _ (d.G.tor _ _ (axis d ni u).property) 0 0
    rw [zero_add,PencilElimination.twice (k := k)] at e
    simp [e,SwitchDiagonal.zero u.c u.add]
  obtain ⟨x,h,n⟩ := FullEight.nonzero p (SectionImage.nz U d.inj z)
  have m := inside ni u.wt
  have l := inside z h
  have q : d.f x ≠ 0 := fun t => n (SectionChart.eq d l (Submodule.zero_mem _)
    (t.trans (map_zero _).symm))
  apply smul_left_injective k q
  dsimp only
  rw [← d.G.act _ (d.G.tor _ _ (axis d ni u).property) _ _ (on_root d z h),d.G.restricted]
  change ⁅d.f u.v,⁅d.f u.v,d.f x⁆⁆ = _
  rw [← d.image.lie _ m _ l,← d.image.lie _ m _ ((alg T U).lie_mem m l),u.sq _ _ h,map_smul]

noncomputable def coeff : SpecialShift.Coeff d.G (axis d ni u) where
  c j := u.c (U j)
  add a b := by rw [map_add,u.add]
  zero := by rw [map_zero,SwitchDiagonal.zero u.c u.add]
  fixed := u.fixed
  eq j := (scalar d ni u j).symm
  nz j := u.nz _

variable (kill : ∀ x : T.X (U i), Thin (T.X (U i)) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0)

include kill in
theorem killed : SpecialDerivation.Killed d.regular d.b (axis d ni u) := by
  letI : LieAlgebra.IsSimple k Q := (SectionSimple.section_frame U p d.inj d.f d.image).1
  intro x hx
  obtain ⟨y,rfl⟩ := (SectionKernel.bijective d ni).2 x
  have h : Thin (T.X (U i)) y := by
    refine (criterion d ni y).mpr ((SectionKernel.bijective d ni).1 ?_)
    rw [SectionKernel.act,hx,map_zero]
  have m := inside ni u.wt
  have a := inside ni y.property
  have b : F u y ∈ space T U := by
    rw [SwitchAxis.value u y.property]
    exact (space T U).add_mem ((space T U).smul_mem _ a) ((alg T U).lie_mem m a)
  have e : (mapRoot d ni y : Q) + ⁅(axis d ni u : Q),(mapRoot d ni y : Q)⁆ = d.f (F u y) := by
    change d.f y + ⁅d.f u.v,d.f y⁆ = _
    rw [SwitchAxis.value u y.property,u.fixed,add_zero,one_smul,map_add,d.image.lie _ m _ a]
  rw [e]
  apply simple_ad_injective (k := k)
  apply LieDerivation.ext
  intro w
  obtain ⟨v,t,rfl⟩ := d.image.onto w
  rw [ad_apply,d.G.restricted,← d.image.lie _ b _ t,
    ← d.image.lie _ b _ ((alg T U).lie_mem b t),kill _ h,map_zero,map_zero,LieDerivation.zero_apply]

include kill ni in
theorem binary :
    ∃ j l, PencilLabels.Free i j l ∧
      let w := d.b.β j l / d.b.β i j + u.c (U l) + u.c (U j) * (d.b.β i l / d.b.β i j)
      w = 0 ∨ w = 1 := by
  let e := coeff d ni u
  have t := SpecialPoint.chart d.regular d.b d.S.directSum (axis d ni u) d.res ni e
    (killed d ni u kill)
  obtain ⟨j,ij⟩ := PencilLocal.other _ ni
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  rcases t.ranks j l g with r|r
  · exact ⟨j,l,g,r.2.2.1⟩
  have a := PencilTwist.flip (PencilTwist.plus ij)
  obtain ⟨s,h⟩ := PencilPropagation.basis _ _ a
  exact ⟨_,_,h,(SpecialTorus.bit _ t h).mp r.1⟩

end LieCharTwo.AxisChart
