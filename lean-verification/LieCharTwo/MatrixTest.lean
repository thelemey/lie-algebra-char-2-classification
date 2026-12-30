import LieCharTwo.FourPair

namespace LieCharTwo.MatrixTest

open Module LinearMap

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) (dual : ∀ v, v ≠ 0 → ∃ z, B z v = 1)
  (sym : ∀ x y, B x y = B y x) (alt : B.IsAlt)

def wedge (v z : E) : End k E := (B z).smulRight v + (B v).smulRight z

def row (R S : End k E) : LinearMap.BilinForm k E :=
  LinearMap.comp B R + (LinearMap.comp B S).flip

omit [CharP k 2] in
theorem eval (R S : End k E) (u v : E) : row B R S u v = B (R u) v + B (S v) u := rfl

variable (R S : End k E) (T : E → k)
  (unit : ∀ u, row B R S u u = 0)
  (test : ∀ u v z, row B R S u (wedge B v z u) + B v z * T u = 0)

omit [CharP k 2] in
include dual alt sym unit test in
theorem eliminate (u : E) (n : u ≠ 0) : T u = 0 := by
  obtain ⟨z,g⟩ := dual u n
  have t := test u u z
  have e : wedge B u z u = u := by
    change B z u • u + B u u • z = u
    rw [g,one_smul,alt u,zero_smul,add_zero]
  rwa [e,sym u z,g,unit,zero_add,one_mul] at t

omit [CharP k 2] in
include dual alt sym unit test in
theorem orthogonal (u v : E) (m : B u v = 0) : row B R S u v = 0 := by
  by_cases n : u = 0
  · simp [n]
  obtain ⟨z,g⟩ := dual u n
  have t := test u v z
  have e : wedge B v z u = v := by
    change B z u • v + B v u • z = v
    rw [g,one_smul,sym v u,m,zero_smul,add_zero]
  rwa [e,eliminate B dual sym alt R S T unit test u n,mul_zero,add_zero] at t

omit [CharP k 2] in
include dual alt sym unit test in
theorem compare [Nontrivial E] : ∃ c : k, ∀ u v, B (R u) v + B (S v) u = c * B u v := by
  obtain ⟨v,n⟩ := exists_ne (0 : E)
  obtain ⟨u,g⟩ := dual v n
  have e := FourPair.factor B dual (row B R S) (orthogonal B dual sym alt R S T unit test) g
  refine ⟨row B R S u v,fun x y => ?_⟩
  rw [← eval,e,smul_eq_mul,mul_comm]

end LieCharTwo.MatrixTest
