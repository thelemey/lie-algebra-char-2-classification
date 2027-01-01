import LieCharTwo.AxisLabels

namespace LieCharTwo.AxisData

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionKernel SwitchAxis

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n} [IsAlgClosed k]
  (d : Chart p U Q) {i j : I} (ni : i ≠ 0) (u : Axis T (U i))

open SectionGlue AxisLift AxisChart

variable {v : Index n → L} (m : Family p v)
  (dim : finrank k (Submodule.span k (Set.range v)) = 2)
  {z : L} (h : z ∈ Submodule.span k (Set.range v)) (e : p.χ (U i) z = 1)
  (r : ∀ j, shift p u z j ^ 2 = shift p u z j)
  (kill : ∀ x : T.X (U i), Thin (T.X (U i)) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0)

noncomputable def W := SpecialGrading.spaces (coeff d ni u) d.S.directSum
noncomputable def G : PencilSwitch.Grading (W d ni u) :=
  SpecialGrading.move (coeff d ni u) d.S.directSum
noncomputable def N (j : I) : End k (W d ni u j) :=
  SpecialPencil.op d.regular d.b d.S.directSum (axis d ni u) d.res ni (coeff d ni u) j
noncomputable def label := SpecialPencil.label d.regular d.b (axis d ni u) (coeff d ni u)

include m dim h e r kill in
theorem agree {t : Q} (a : SpecialTorus.Torus (G d ni u) i (N d ni u) t) (j : I) :
    (G d ni u).χ j t = shift p u z (U j) := by
  by_cases nj : j = 0
  · subst j
    have q := (G d ni u).add _ a.1 0 0
    rw [zero_add,PencilElimination.twice (k := k)] at q
    rw [q,map_zero,SwitchDiagonal.zero _ (AxisLift.add p u z)]
  by_cases b : i = j
  · subst j; rw [a.2.1,shift,e,u.fixed,zero_mul,add_zero]
  have ij : PencilTwist.Pair i j := ⟨ni,nj,b⟩
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  have B : SpecialTorus.Chart (G d ni u) i (N d ni u) (label d ni u) :=
    SpecialPoint.chart d.regular d.b d.S.directSum (axis d ni u) d.res ni (coeff d ni u)
      (killed d ni u kill)
  have f := SpecialTorus.bit _ B g
  have w : label d ni u j l = _ := AxisLabels.label d ni u m dim h e g
  obtain ⟨x,y,_,q,_⟩ := PencilEdges.nonzero d.b g
  have ne : d.b.β i l / d.b.β i j ≠ 1 := fun t => q (by
    rw [(div_eq_one_iff_eq x).mp t,PencilElimination.twice (k := k)])
  rw [w,AxisLabels.binary (r _) (r _) (div_ne_zero y x) ne] at f
  rcases a.2.2.2 _ ij with ⟨t,h⟩|⟨t,h⟩
  · exact t.trans (f.mp h).symm
  have v := (AxisLabels.bit.mp (r (U j))).resolve_left (fun g => by
    have eq : finrank k (range (N d ni u j)) = 2 := f.mpr g
    omega)
  exact t.trans v.symm

include kill in
theorem layers (sz : finrank k d.S.H = 3) :
    ∃ t c, OddLayers.Layers (G d ni u) i (N d ni u) (label d ni u) t c := by
  let b := coeff d ni u
  have g := killed d ni u kill
  have ch := SpecialPoint.chart d.regular d.b d.S.directSum (axis d ni u) d.res ni b g
  obtain ⟨t,q,_⟩ := SpecialTorus.exists_unique _ ch
  obtain ⟨j,ij⟩ := PencilLocal.other _ ni
  obtain ⟨l,w⟩ := PencilPropagation.basis _ _ ij
  have a := SpecialPoint.data d.regular d.b d.S.directSum (axis d ni u) d.res ni b g q
  have r := SpecialSection.central d.regular d.b d.S.directSum (axis d ni u) d.res ni b g w
  refine ⟨t,OddLayers.construct _ a (SpecialGrading.internal b d.S.directSum)
    ((SpecialGrading.iso b d.S.directSum 0).finrank_eq.symm.trans sz) r.1 ?_⟩
  intro j l r e x y
  exact Subtype.ext (SpecialDerivation.leibniz d.regular d.b d.S.directSum (axis d ni u) x y)

end LieCharTwo.AxisData
