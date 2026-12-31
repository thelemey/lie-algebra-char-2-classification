import LieCharTwo.SectionWeights
import LieCharTwo.Note208

namespace LieCharTwo.SectionActive

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination LinearMap

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {S : Frame k L 3} (G : Grading S.X) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal S.X) {i j l : I}

/-- A vanishing nilpotent part forces the entire bracket space into a line. -/
theorem small (hi : i ≠ 0) (z : mainOp p i = 0) :
    finrank k (SectionWeights.J S i) ≤ 1 := by
  obtain ⟨j,ij⟩ := other i hi
  let A := SectionWeights.J S i
  have prop (r : I) (x : L) (m : x ∈ A) :
      p.β i j * G.χ r x = p.β i r * G.χ j x := by
    induction m using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a,ma,b,mb,rfl⟩ := hu
      obtain ⟨t,e⟩ := CentralGenerated.proportional G h p hi z ⟨a,ma⟩ ⟨b,mb⟩
      change ∀ v, G.χ v ⁅a,b⁆ = p.β i v * t at e
      rw [e,e]; ring
    | zero => simp
    | add a b _ _ x y => rw [map_add,map_add,mul_add,mul_add,x,y]
    | smul a b _ x =>
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      linear_combination a * x
  have inj : Function.Injective ((G.χ j).comp A.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    change G.χ j x = 0 at e
    apply Subtype.ext
    apply G.sep _ (SectionWeights.sub S i x.property)
    intro r
    have d := prop r x x.property
    rw [e,mul_zero] at d
    exact (mul_eq_zero.mp d).resolve_left (p.nz _ _ ij)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

include s in
theorem all (rank : ∀ a, a ≠ 0 → finrank k (SectionWeights.J S a) = 2) :
    Note208.Result G h p := by
  apply Note208.result G h p s
  intro i hi z
  have t := small G h p hi z
  rw [rank _ hi] at t
  omega

end LieCharTwo.SectionActive
