import Mathlib

namespace LieCharTwo.DirectionLift

open Module LinearMap

variable {k H X Y Z : Type*} [Field k] [CharP k 2] [AddCommGroup H] [Module k H]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

theorem isolate (B : LinearMap.BilinForm k Z) (nd : B.Nondegenerate)
    (F : X →ₗ[k] Y →ₗ[k] Z) (P : End k X) (Q : End k Y)
    (rise : ∃ x, P x = 0 ∧ Function.Injective (F x)) (nz : Q ≠ 0)
    (u v : H) (h : ∀ x y w, B (F (P x) y) w • u + B (F x (Q y)) w • v = 0) : v = 0 := by
  obtain ⟨x,a,g⟩ := rise
  by_contra n
  apply nz
  apply LinearMap.ext
  intro y
  change Q y = 0
  apply g
  rw [map_zero]
  apply nd.1
  intro w
  have t := h x y w
  rw [a,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,zero_smul,zero_add] at t
  exact (smul_eq_zero.mp t).resolve_right n

theorem equal (B : LinearMap.BilinForm k Z) (nd : B.Nondegenerate)
    (F : X →ₗ[k] Y →ₗ[k] Z) (P : End k X) (Q : End k Y) (R : End k Z)
    (px : ∃ x, P x = 0 ∧ Function.Injective (F x))
    (qy : ∃ y, Q y = 0 ∧ Function.Injective (F.flip y)) (np : P ≠ 0) (nq : Q ≠ 0)
    (der : ∀ x y, R (F x y) = F (P x) y + F x (Q y))
    (a b u v w : H)
    (jacobi : ∀ x y z,
      (B (F x y) z • a + B (F (P x) y) z • u) +
      (B (F x y) z • b + B (F x (Q y)) z • v) =
      B (F x y) z • (a+b) + B (R (F x y)) z • w) : u = w ∧ v = w := by
  have f (x y z) : B (F (P x) y) z • (u-w) + B (F x (Q y)) z • (v-w) = 0 := by
    have e := jacobi x y z
    rw [der,map_add,LinearMap.add_apply,smul_add,add_smul] at e
    rw [smul_sub,smul_sub]
    linear_combination (norm := module) e
  constructor
  · apply sub_eq_zero.mp
    refine isolate B nd F.flip Q P qy np (v-w) (u-w) ?_
    intro y x z
    rw [add_comm]
    exact f x y z
  exact sub_eq_zero.mp (isolate B nd F P Q px nq _ _ f)

end LieCharTwo.DirectionLift
