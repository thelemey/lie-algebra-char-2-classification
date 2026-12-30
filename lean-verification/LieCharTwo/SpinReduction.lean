import LieCharTwo.NormalAction
import LieCharTwo.MomentGlue
import LieCharTwo.TablePlane

namespace LieCharTwo.SpinReduction

open Module FullEight DualAxes PlaneParity PlaneCharacter NormalAction

attribute [local instance] PlaneLie.ring PlaneLie.algebra

variable {k L R : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {T' : Frame k R 3} {q : Data T'} (t : Axes q)

theorem normalized :
    ∃ U : (PlaneData.I → k) ≃ₗ⁅k⁆ alg z, SpinRelations.Normal (TableDiagram.diagram k) (read (act z) U) := by
  obtain ⟨E⟩ := TablePlane.identify k
  obtain ⟨F⟩ := EvenPlane.identify z
  obtain ⟨χ,n,s⟩ := character z
  have g : NormalAction.Character (act z) χ := ⟨representation z,
    fun e => n (by rw [e,LinearMap.zero_apply]),s⟩
  exact obtain_normal _ g (E.trans F.symm)

include z t in
theorem unique : Nonempty (L ≃ₗ⁅k⁆ R) := by
  obtain ⟨U,u⟩ := normalized z
  obtain ⟨V,v⟩ := normalized t
  have a := (dimensions z).2
  have b := (dimensions t).2
  obtain ⟨E,h⟩ := SpinModule.unique _ _ _ u v a b
  have irr : ProportionalForms.Irreducible (fun x => act z x) :=
    fun M m => SpinModule.irreducible _ _ u a M (fun x => m (U x))
  apply MomentGlue.recover z t (U.symm.trans V) E irr
  intro x w
  obtain ⟨y,rfl⟩ := U.surjective x
  change E (act z (U y) w) = act t (V (U.symm (U y))) (E w)
  rw [U.symm_apply_apply]
  exact h y w

end LieCharTwo.SpinReduction
