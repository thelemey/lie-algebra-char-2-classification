import LieCharTwo.AxisLift
import LieCharTwo.DirectionPlane

namespace LieCharTwo.AxisCover

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionGlue SectionIntrinsic SwitchAxis AxisLift

theorem cover (h : 3 < n) (ni : i ≠ 0) (j l : Index n) :
    ∃ U : I →+ Index n, Function.Injective U ∧ U a = i ∧
      (∃ x, U x = j) ∧ (∃ y, U y = l) := by
  by_cases e : j ≠ 0 ∧ i ≠ j
  · obtain ⟨U,inj,x,y,t⟩ := SectionEmbed.through h ni e.1 e.2 l
    exact ⟨U,inj,x,⟨b,y⟩,t⟩
  obtain ⟨r,nr,w⟩ := SectionEmbed.other h i
  obtain ⟨U,inj,x,_,t⟩ := SectionEmbed.through h ni nr w l
  refine ⟨U,inj,x,?_,t⟩
  by_cases z : j = 0
  · exact ⟨0,(map_zero _).trans z.symm⟩
  exact ⟨a,x.trans (Classical.byContradiction fun g => e ⟨z,g⟩)⟩

variable (ni : i ≠ 0) (u : Axis T i) {v : Index n → L} (m : Family p v)
  (kill : ∀ x : T.X i, Thin (T.X i) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0)

include h rows ni m kill in
theorem pair (j l : Index n) : ∃ z ∈ Submodule.span k (Set.range v), p.χ i z = 1 ∧
    shift p u z j ^ 2 = shift p u z j ∧ shift p u z l ^ 2 = shift p u z l := by
  obtain ⟨U,inj,e,⟨x,g⟩,⟨y,f⟩⟩ := cover h ni j l
  subst i
  obtain ⟨d⟩ := SectionChart.make p U inj (rows U inj)
  obtain ⟨z,t,a,r⟩ := section_point d (show FanoDirections.a ≠ 0 by decide) u m kill
  exact ⟨z,t,a,g ▸ r x,f ▸ r y⟩

include ni m in
theorem coordinate (dim : finrank k (Submodule.span k (Set.range v)) = 2)
    {g z : L} (mg : g ∈ Submodule.span k (Set.range v)) (eg : p.χ i g = 1)
    (mz : z ∈ Submodule.span k (Set.range v)) (ez : p.χ i z = 1) :
    ∃ t : k, z = g + t • v i := by
  have r := m.mark i ni
  have a := diag p i _ (SectionIntrinsic.mem r)
  have w := DirectionPlane.independent (p.χ i) r.2.1 a (show p.χ i g ≠ 0 by rw [eg]; exact one_ne_zero)
  have h : (k ∙ v i) ⊔ (k ∙ g) = Submodule.span k (Set.range v) :=
    Submodule.eq_of_le_of_finrank_eq (sup_le (SpanOne.le (Submodule.subset_span ⟨i,rfl⟩))
      (SpanOne.le mg)) (w.trans dim.symm)
  rw [← h] at mz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp mz
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_add,map_smul,map_smul,a,eg,smul_zero,zero_add,smul_eq_mul,mul_one] at ez
  exact ⟨s,by rw [ez,one_smul,add_comm]⟩

end LieCharTwo.AxisCover
