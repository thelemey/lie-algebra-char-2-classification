import Mathlib

namespace LieCharTwo.PencilElimination

open Module

variable {k V W : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {D T U : End k V} {h j : k}

include k in
theorem twice (x : V) : x + x = 0 := by
  rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]

def H (D : End k V) (h : k) : End k V := h • 1 + h^2 • D

def P (D : End k V) (h : k) : End k V := h⁻¹ • 1 + D

def E (D T : End k V) (h a : k) : End k V := T + (h^2+a) • P D h

variable (d : ∀ x, D (D x) = 0) (t : ∀ x, D (T x) = T (D x) + x)

include d in
theorem inverse (nh : h ≠ 0) (x : V) : H D h (P D h x) = x := by
  simp only [H,P,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,d,
    smul_zero,add_zero,smul_add,smul_smul,inv_mul_cancel₀ nh,one_smul,show h⁻¹*h^2 = h by field_simp]
  rw [add_assoc,twice (k := k),add_zero]

include d in
theorem square (h : k) (x : V) : P D h (P D h x) = (h⁻¹)^2 • x := by
  simp only [P,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,d,
    add_zero,smul_add,smul_smul]
  rw [add_assoc,twice (k := k),add_zero,sq]

include d t in
theorem conjugate (nh : h ≠ 0) (a : k) (x : V) :
    H D h (E D T h a x) = T (H D h x) + a • x := by
  rw [E,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,inverse d nh]
  simp only [H,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,t]
  linear_combination (norm := module) twice (k := k) (h^2 • x)

omit [CharP k 2] in
include t in
theorem shift (u : ∀ x, D (U x) = U (D x) + x) (h j a c : k) (x : V) :
    E D U j c (E D T h a x) - E D T h a (E D U j c x) =
      U (T x) - T (U x) + ((j^2+c)-(h^2+a)) • x := by
  simp only [E,P,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,t,u]
  module

include d t in
theorem eliminate (u : ∀ x, D (U x) = U (D x) + x) (nh : h ≠ 0) (nj : j ≠ 0)
    (a b c e : k) (A B X Y : V →ₗ[k] W) (inj : Function.Injective A)
    (w : ∀ x, A (H D h x) = B (H D j x))
    (p : ∀ x, X (H D h x) + b • A x = B (U (H D j x)) + c • B x)
    (q : ∀ x, Y (H D j x) + e • B x = A (T (H D h x)) + a • A x)
    (r : ∀ x, X (T (H D h x)) + a • X x + b • A (T x) =
      Y (U (H D j x)) + c • Y x + e • B (U x)) :
    ∃ s : k, ∀ x, U (T x) - T (U x) = s • x := by
  let Z := A.comp (H D h)
  have za (x) : Z x = A (H D h x) := rfl
  have zb (x) : Z x = B (H D j x) := w x
  have injZ : Function.Injective Z := by
    intro x y he
    rw [za,za] at he
    have g (v : V) : P D h (H D h v) = v := by
      simp only [H,P,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,d,
        add_zero,smul_add,smul_smul,mul_inv_cancel₀ nh,one_smul,show h^2*h⁻¹ = h by field_simp]
      rw [add_assoc,twice (k := k),add_zero]
    simpa only [g] using congrArg (P D h) (inj he)
  have fx (x) : X (H D h x) + b • A x = Z (E D U j c x) := by
    rw [zb,conjugate d u nj,map_add,map_smul,p]
  have fy (x) : Y (H D j x) + e • B x = Z (E D T h a x) := by
    rw [za,conjugate d t nh,map_add,map_smul,q]
  let f := (h^2+a)*(h⁻¹)^2
  let g := (j^2+c)*(j⁻¹)^2
  have pa (x) : A (P D h x) = (h⁻¹)^2 • Z x := by
    rw [← map_smul,← square d,za,inverse d nh]
  have pb (x) : B (P D j x) = (j⁻¹)^2 • Z x := by
    rw [← map_smul,← square d,zb,inverse d nj]
  refine ⟨b*f-e*g-((j^2+c)-(h^2+a)),fun x => ?_⟩
  have m := fx (E D T h a x)
  have n := fy (E D U j c x)
  rw [conjugate d t nh,map_add,map_smul] at m
  rw [conjugate d u nj,map_add,map_smul] at n
  have i : A (E D T h a x) = A (T x) + f • Z x := by
    rw [E,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,pa,smul_smul]
  have l : B (E D U j c x) = B (U x) + g • Z x := by
    rw [E,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,pb,smul_smul]
  rw [i] at m
  rw [l] at n
  apply injZ
  have eq := congrArg Z (shift t u h j a c x)
  simp only [map_add,map_sub,map_smul] at eq ⊢
  linear_combination (norm := module) r x - m + n - eq

end LieCharTwo.PencilElimination
