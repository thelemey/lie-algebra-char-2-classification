import Mathlib

namespace LieCharTwo.SpanOne

theorem le {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {M : Submodule k V} {x : V}
    (m : x ∈ M) : k ∙ x ≤ M := by
  apply Submodule.span_le.mpr
  intro y t
  have e : y = x := t
  rwa [e]

end LieCharTwo.SpanOne
