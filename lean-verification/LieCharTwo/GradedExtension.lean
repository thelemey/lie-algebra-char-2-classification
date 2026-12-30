import Mathlib

namespace LieCharTwo.GradedExtension

open Polynomial

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Coefficients can be tested away from the zero of the scaling parameter. -/
theorem coefficients [Infinite k] {n : ℕ} (a : Fin n → k)
    (h : ∀ t : k, t ≠ 0 → ∑ i, t^i.val * a i = 0) : ∀ i, a i = 0 := by
  let p : k[X] := ∑ i, C (a i) * X^i.val
  have hz : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
    intro t ht
    have ht' : t ≠ 0 := ht.2
    simp only [Set.mem_ofPred, p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    simpa only [mul_comm] using h t ht'
  intro j
  have u := congrArg (fun q : k[X] => q.coeff j.val) hz
  simpa [p, coeff_C_mul_X_pow, Fin.val_inj] using u

/-- Index i stands for weight i - 1. This only splits the linear equations. -/
theorem separate [Infinite k] {n : ℕ} (L : V →ₗ[k] (ι → k)) (z : Fin n → V)
    (h : ∀ t : k, t ≠ 0 → L (∑ i, (t^i.val / t) • z i) = 0) : ∀ i, L (z i) = 0 := by
  intro i
  funext j
  apply coefficients (fun l => L (z l) j) _ i
  intro t ht
  have g := congrFun (h t ht) j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at g
  have e := congrArg (fun x : k => t*x) g
  simpa only [Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ ht, mul_zero] using e

/-- Conditional only on the kernel calculations on the four excluded degrees. -/
theorem support [Infinite k] (L : V →ₗ[k] (ι → k)) (z : Fin 6 → V)
    (h : ∀ t : k, t ≠ 0 → L (∑ i, (t^i.val / t) • z i) = 0)
    (test : ∀ i, i ≠ 0 → i ≠ 2 → L (z i) = 0 → z i = 0) :
    ∑ i, z i = z 0 + z 2 := by
  have hz := separate L z h
  have e (i : Fin 6) (hi : i ≠ 0) (hj : i ≠ 2) := test i hi hj (hz i)
  simp [Fin.sum_univ_succ, e 1 (by decide) (by decide), e 3 (by decide) (by decide),
    e 4 (by decide) (by decide), e 5 (by decide) (by decide)]

abbrev Block (k : Type*) := Fin 4 → k

def pairing (θ : k) (a b : Block k) : k :=
  a 0*b 1 + a 1*b 0 + θ*a 2*b 3 + a 3*b 2

theorem code_ne {z : k} (h : z^3 = z+1) : z^2+z+1 ≠ 0 := by
  intro e
  have a : z = 0 := by linear_combination (z-1)*e - h
  simp [a] at h

def coordinates {θ : k} (hne : θ ≠ 0) : Block k ≃ₗ[k] Block k where
  toFun b := ![b 1, b 0, θ*b 3, b 2]
  invFun v := ![v 1, v 0, v 3, θ⁻¹*v 2]
  left_inv b := by ext i; fin_cases i <;> simp [hne]
  right_inv v := by ext i; fin_cases i <;> simp [hne]
  map_add' a b := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c b := by ext i; fin_cases i <;> simp; ring

theorem incidence {θ : k} (hne : θ ≠ 0) (a b : Block k) :
    pairing θ a b = ∑ i, a i * coordinates hne b i := by
  simp [pairing, coordinates, Fin.sum_univ_succ]
  ring

theorem nondegenerate {θ : k} (hne : θ ≠ 0) {b : Block k}
    (h : ∀ a, pairing θ a b = 0) : b = 0 := by
  apply (coordinates hne).injective
  rw [map_zero]
  ext i
  have t := h (Pi.single i 1)
  rw [incidence hne] at t
  simpa [Pi.single_apply] using t

theorem scale (θ α β : k) (a b : Block k) :
    pairing θ (α • a) (β • b) = α*β*pairing θ a b := by
  simp [pairing]
  ring

/-- Simultaneous scaling of both blocks requires a free central generator. -/
theorem independent [IsAlgClosed k] {α β : k} (ha : α ≠ 0) (hb : β ≠ 0) :
    ∃ c t : k, c ≠ 0 ∧ t ≠ 0 ∧ c/t = α ∧ c*t = β := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (β/α) (by decide : 0 < 2)
  have ne : t ≠ 0 := by
    intro h
    apply div_ne_zero hb ha
    rw [← ht, h, zero_pow (by decide)]
  refine ⟨α*t, t, mul_ne_zero ha ne, ne, mul_div_cancel_right₀ _ ne, ?_⟩
  rw [mul_assoc, ← pow_two, ht, mul_div_cancel₀ _ ha]

theorem normalize [IsAlgClosed k] (θ : k) (a b : Block k) (i j : Fin 4)
    (ha : a i ≠ 0) (hb : b j ≠ 0) (h : pairing θ a b = 0) :
    ∃ c t : k, c ≠ 0 ∧ t ≠ 0 ∧ ((c/t) • a) i = 1 ∧ ((c*t) • b) j = 1 ∧
      pairing θ ((c/t) • a) ((c*t) • b) = 0 := by
  obtain ⟨c,t,hc,ht,u,v⟩ := independent (inv_ne_zero ha) (inv_ne_zero hb)
  exact ⟨c,t,hc,ht, by rw [u, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha],
    by rw [v, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hb], by rw [scale,h,mul_zero]⟩

theorem fixed_generator {t : k} (ht : t ≠ 0) : (1/t)*((1:k)*t) = 1 := by
  rw [one_mul, div_mul_cancel₀ _ ht]

end LieCharTwo.GradedExtension
