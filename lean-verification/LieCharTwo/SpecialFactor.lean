import LieCharTwo.SpecialNil
import LieCharTwo.PlaneEven
import LieCharTwo.PlaneRadical
import LieCharTwo.PlaneRecognition

namespace LieCharTwo.SpecialFactor

open Module FanoDirections PencilLabels PencilTwist PencilSwitch PencilTable SpecialSizes SpecialIdeal PlaneSection PlaneRows

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} {t : L}

variable {N : ∀ j, End k (W j)} {d : I → I → k} (p : SpecialForms.Data G i N d t)
  (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3)

include p s h in
theorem radical : LieAlgebra.radical k (central k t) = ideal G p s := by
  obtain ⟨q⟩ := PlaneEven.plane G p s h
  have := SpecialNil.nil G p s
  exact PlaneRadical.equal (ideal G p s) q

include p s h in
theorem simple : LieAlgebra.IsSimple k ((central k t) ⧸ ideal G p s) := by
  obtain ⟨q⟩ := PlaneEven.plane G p s h
  exact PlaneModel.simple q

include p s h in
theorem sl_three [IsAlgClosed k] : Nonempty (((central k t) ⧸ ideal G p s) ≃ₗ⁅k⁆ PSL.G k 0) := by
  obtain ⟨q⟩ := PlaneEven.plane G p s h
  exact PlaneRecognition.eight q (quotient_dim G p s h)

end LieCharTwo.SpecialFactor
