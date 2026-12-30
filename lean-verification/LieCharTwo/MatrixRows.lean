import LieCharTwo.MatrixTest

namespace LieCharTwo.MatrixRows

open Module LinearMap MatrixTest

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) (dual : ∀ v, v ≠ 0 → ∃ z, B z v = 1)
  (sym : ∀ x y, B x y = B y x) (alt : B.IsAlt)
  (P Q R P' Q' : End k E) (a b l : k)

/-- Diagonal of the difference of the (x_j,Y_l,V) and (x_l,Y_l,V) rows,
multiplied by L_l. The two unknown degree-zero actions have zero diagonal. -/
def equation (D : End k E) (t : k) (u : E) : Prop :=
  b * (B (D (P u)) u + B (D (Q u)) u + B (P' (D u)) u + B (Q' (D u)) u) +
  t * ((l+a) * B (P u) u + (l+b) * B (Q u) u + l * (B (P' u) u + B (Q' u) u) +
    (a+b) * B (R u) u) = 0

variable (nb : b ≠ 0) (idrow : ∀ u, equation B P Q R P' Q' a b l 1 0 u)
  (extrow : ∀ u v z, equation B P Q R P' Q' a b l (wedge B v z) (B v z) u)

def weighted (u : E) := a * B (P u) u + b * B (Q u) u + (a+b) * B (R u) u

omit [CharP k 2] in
include nb idrow in
theorem unit (u : E) : row B (P+Q) (P'+Q') u u = 0 := by
  have t := idrow u
  simp only [equation,one_apply_eq_self,zero_mul,add_zero] at t
  rw [eval,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply]
  convert (mul_eq_zero.mp t).resolve_left nb using 1
  abel

omit [CharP k 2] in
include sym nb idrow extrow in
theorem test (u v z : E) : row B (P+Q) (P'+Q') u (wedge B v z u) +
    B v z * (b⁻¹ * weighted B P Q R a b u) = 0 := by
  have s (x : E) : B (wedge B v z x) u = B x (wedge B v z u) := by
    change B (B z x • v + B v x • z) u = B x (B z u • v + B v u • z)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym x v,sym x z]
    ring
  have h := extrow u v z
  unfold equation at h
  rw [s,s] at h
  have d := unit B P Q R P' Q' a b l nb idrow u
  simp only [eval,LinearMap.add_apply,map_add] at d ⊢
  apply mul_left_cancel₀ nb
  rw [mul_add,mul_zero,mul_left_comm b (B v z),mul_inv_cancel_left₀ nb]
  unfold weighted
  linear_combination h - (B v z * l) * d

omit [CharP k 2] in
include dual sym alt nb idrow extrow in
theorem relation (u : E) : weighted B P Q R a b u = 0 := by
  by_cases n : u = 0
  · simp [weighted,n]
  have t := eliminate B dual sym alt _ _ _ (unit B P Q R P' Q' a b l nb idrow)
    (test B sym P Q R P' Q' a b l nb idrow extrow) u n
  exact (mul_eq_zero.mp t).resolve_left (inv_ne_zero nb)

omit [CharP k 2] in
include dual sym alt nb idrow extrow in
theorem transfer [Nontrivial E] : ∃ c : k, ∀ u v,
    B ((P+Q) u) v + B ((P'+Q') v) u = c * B u v :=
  compare B dual sym alt _ _ _ (unit B P Q R P' Q' a b l nb idrow)
    (test B sym P Q R P' Q' a b l nb idrow extrow)

end LieCharTwo.MatrixRows
