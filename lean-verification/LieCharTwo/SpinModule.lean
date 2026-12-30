import LieCharTwo.SpinAgree
import LieCharTwo.TransportEnd

namespace LieCharTwo.SpinModule

open Module LinearMap SpinRelations TransportEnd

variable {k S V W : Type*} [Field k] [CharP k 2] [LieRing S] [LieAlgebra k S]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (s : Diagram k S) (A : S →ₗ[k] End k V) (B : S →ₗ[k] End k W)
  (a : Normal s A) (b : Normal s B)

include a in
theorem transfer (E : V ≃ₗ[k] W) : Normal s ((push E).comp A) := by
  constructor
  · intro x y
    simp only [comp_apply,← TransportEnd.mul,a.lie x y,map_add]
  · simp only [comp_apply,← TransportEnd.mul,a.f,TransportEnd.one]
  · simp only [comp_apply,← TransportEnd.mul,a.t]
  · intro i; simp only [comp_apply,← TransportEnd.mul,a.d,map_zero]
  · intro i; simp only [comp_apply,← TransportEnd.mul,a.u,map_zero]
  intro i; simp only [comp_apply,← TransportEnd.mul,a.r,map_zero]

variable [IsAlgClosed k] [FiniteDimensional k V] [FiniteDimensional k W]
  (dv : finrank k V = 32) (dw : finrank k W = 32)

include a dv in
theorem irreducible (M : Submodule k V) (m : ∀ x, ∀ w ∈ M, A x w ∈ M) : M = ⊥ ∨ M = ⊤ :=
  SpinCore.irreducible (core s A a) dv M (m s.f) (m s.t) (fun i => m (s.u i)) (fun i => m (s.r i))

include a b dv dw in
theorem unique : ∃ E : V ≃ₗ[k] W, ∀ x w, E (A x w) = B x (E w) := by
  obtain ⟨E,f,t,u,r⟩ := SpinCore.compare (core s A a) (core s B b) dv dw
  have move (x : S) (h : ∀ w, E (A x w) = B x (E w)) : (push E).comp A x = B x := by
    apply TransportEnd.faithful E
    intro w
    rw [comp_apply,TransportEnd.act,h]
  have e : EqualCore s ((push E).comp A) B :=
    ⟨move s.f f,move s.t t,fun i => move _ (u i),fun i => move _ (r i)⟩
  have z := SpinAgree.all s _ B (transfer s A a E) b e dw
  refine ⟨E,fun x w => ?_⟩
  rw [← TransportEnd.act E (A x) w]
  exact LinearMap.congr_fun (LinearMap.congr_fun z x) (E w)

end LieCharTwo.SpinModule
