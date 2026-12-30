import LieCharTwo.MatrixRows
import LieCharTwo.Transvections

namespace LieCharTwo.MatrixSystem

open Module LinearMap MatrixRows Transvections

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) {F H K D P P' Q Q' R : End k E} {a b l t : k}

def Row (F H D P P' R : End k E) (a b l t : k) := ∀ u,
  H u + F u + (D (P u) + ((l+a)/b*t) • P u) + (((a+b)/b*t) • R u + P' (D u + (l/b*t) • u)) = 0

omit [CharP k 2] in
theorem diagonal (nb : b ≠ 0) (h : ∀ u, B (H u) u = 0) (e : Row F H D P P' R a b l t) (u : E) :
    b * B (F u) u + b * (B (D (P u)) u + B (P' (D u)) u) +
      t * ((l+a) * B (P u) u + l * B (P' u) u + (a+b) * B (R u) u) = 0 := by
  have g := congrArg (fun x => B x u) (e u)
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h,map_zero,
    LinearMap.zero_apply,zero_add] at g
  field_simp at g
  convert g using 1 <;> ring

theorem compare (nb : b ≠ 0) (h : ∀ u, B (H u) u = 0) (w : ∀ u, B (K u) u = 0)
    (e : Row F H D P P' R a b l t) (g : Row F K D Q Q' 0 b b l t) (u : E) :
    equation B P Q R P' Q' a b l D t u := by
  have m := diagonal B nb h e u
  have n := diagonal B nb w g u
  rw [LinearMap.zero_apply,map_zero,LinearMap.zero_apply,mul_zero,add_zero] at n
  unfold equation
  linear_combination m + n - b * twice (k := k) (B (F u) u)

omit [CharP k 2] in
theorem reduce {p q r : k} (e : Row F H D (p • 1) (q • 1) (r • 1) a b l t) :
    H + F + (p+q) • D + (((l+a)/b*t*p + (a+b)/b*t*r + l/b*t*q) • (1 : End k E)) = 0 := by
  ext u
  have h := e u
  simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,
    LinearMap.zero_apply] at h ⊢
  convert h using 1
  module

omit [CharP k 2] in
theorem difference {p q r : k} (e : Row F H D (p • 1) (q • 1) (r • 1) a b l t)
    (τ : End k E →ₗ[k] k) (s : τ 1 = 0) (d : τ D = 1) : τ H + τ F + (p+q) = 0 := by
  have w := congrArg τ (reduce e)
  rwa [map_add,map_add,map_add,map_smul,map_smul,s,d,smul_zero,add_zero,smul_eq_mul,mul_one,map_zero] at w

end LieCharTwo.MatrixSystem
