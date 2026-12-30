import LieCharTwo.FieldEight
import LieCharTwo.Note212

namespace LieCharTwo.ModelField59

open SparseEight

abbrev K := GaloisField 2 3

theorem finite : ∃ (z : K) (hz : z^3 = z+1),
    letI := ModelLie59.ring z hz
    letI := ModelLie59.algebra z hz
    Note212.Model K (I → K) := by
  obtain ⟨z,hz⟩ := FieldEight.concrete
  exact ⟨z,hz,Note212.model z hz⟩

variable {k k' : Type*} [Field k] [Field k'] (f : k →+* k') (z : k)

theorem coordinates (i : PairMinor.F) : f (PairMinor.val z i) = PairMinor.val (f z) i := by
  fin_cases i <;> simp [PairMinor.val]

theorem cubic (hz : z^3 = z+1) : f z ^ 3 = f z + 1 := by
  rw [← map_pow,hz,map_add,map_one]

variable [CharP k 2] [CharP k' 2]

/-- Every structure constant is carried to the coefficient of the scalar extension. -/
theorem constants (hz : z^3 = z+1) (i j l : I) :
    letI := ModelLie59.ring z hz
    letI := ModelLie59.ring (f z) (cubic f z hz)
    f (⁅(Pi.basisFun k I) i,(Pi.basisFun k I) j⁆ l) =
      ⁅(Pi.basisFun k' I) i,(Pi.basisFun k' I) j⁆ l := by
  rw [ModelLie59.basis z hz,ModelLie59.basis (f z) (cubic f z hz)]
  exact coordinates f z _

omit [CharP k 2] in
theorem extension (hz : z^3 = z+1) :
    letI := ModelLie59.ring (f z) (cubic f z hz)
    letI := ModelLie59.algebra (f z) (cubic f z hz)
    Note212.Model k' (I → k') := Note212.model (f z) (cubic f z hz)

end LieCharTwo.ModelField59
