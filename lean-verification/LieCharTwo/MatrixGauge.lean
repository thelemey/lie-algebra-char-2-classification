import LieCharTwo.Transvections

namespace LieCharTwo.MatrixGauge

open Module Transvections

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  {P Q D : End k E} (τ : End k E →ₗ[k] k) (s : τ 1 = 0)

omit [CharP k 2] in
include s in
theorem adjust {r : k} (a b : k) (g : P + Q + D = r • (1 : End k E)) :
    let F := D + (a * τ D) • (1 : End k E)
    P + (F + (b * τ F) • (1 : End k E) + Q) = (r + (a+b)*τ D) • (1 : End k E) := by
  dsimp only
  rw [map_add,map_smul,s,smul_zero,add_zero,add_smul,← g,add_mul,add_smul]
  abel

theorem erase {r a b : k} (n : b ≠ 0) (e : r = τ D * (1+1/b) * a) :
    r • (1 : End k E) + (D + ((b+a)/b * τ D) • (1 : End k E) +
      (D + (τ D * (a+1)) • (1 : End k E))) = 0 := by
  have t : r + (b+a)/b * τ D + τ D * (a+1) = 0 := by
    rw [e]
    field_simp
    linear_combination (a*b+a+b) * twice (k := k) (τ D)
  calc
    _ = D + D + (r + (b+a)/b * τ D + τ D * (a+1)) • (1 : End k E) := by
      rw [add_smul,add_smul]; abel
    _ = 0 := by rw [t,zero_smul,twice (k := k),add_zero]

theorem base [Nontrivial E] {r : k} (e : P + P + D = (0 : k) • (1 : End k E))
    (g : Q + Q + D = r • (1 : End k E)) : D = 0 ∧ r = 0 := by
  rw [twice (k := k),zero_add,zero_smul] at e
  rw [twice (k := k),zero_add,e] at g
  exact ⟨e,(smul_eq_zero.mp g.symm).resolve_right one_ne_zero⟩

end LieCharTwo.MatrixGauge
