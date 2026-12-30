import LieCharTwo.PlaneFrame
import LieCharTwo.ClassificationTwo

namespace LieCharTwo.PlaneRecognition

open Module PlaneModel
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

theorem sl (k : Type*) [Field k] [CharP k 2] :
    Function.Bijective (PSL.π (k := k) (n := 0)) := by
  refine ⟨?_,PSL.onto k 0⟩
  intro x y e
  have a : x-y ∈ (PSL.Z k 0).toSubmodule := PSL.zero_iff.mp (by rw [map_sub,e,sub_self])
  rw [PSL.center3,Submodule.mem_bot] at a
  exact sub_eq_zero.mp a

variable [IsAlgClosed k] [FiniteDimensional k L] (p : Plane k L)

include p in
theorem eight (dim : finrank k L = 8) : Nonempty (L ≃ₗ⁅k⁆ PSL.G k 0) := by
  letI := PlaneModel.simple p
  letI : Fact (0 ≤ (1 : ℕ)) := ⟨by decide⟩
  letI := PSL.simple k 0
  have d : finrank k (PSL.Q k 0) = 8 := PSL.dim_Q k 0 (by decide)
  obtain ⟨e⟩ := Frame.Characters.unique_big (PlaneFrame.self p).hasRank
    (PSL.self k 0).hasRank (dim.trans d.symm) (by omega)
  exact ⟨e.trans (LieEquiv.ofBijective PSL.π (sl k)).symm⟩

include p in
theorem large (dim : finrank k L = 26) : Nonempty (L ≃ₗ⁅k⁆ Sp8.Q k) := by
  letI := PlaneModel.simple p
  letI := Sp8.simple k
  exact Frame.Characters.unique_big (PlaneFrame.self p).hasRank (Sp8.self k).hasRank
    (dim.trans (Sp8.dim_Q k).symm) (by omega)

end LieCharTwo.PlaneRecognition
