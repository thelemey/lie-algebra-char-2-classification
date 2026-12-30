import Mathlib

namespace LieCharTwo.FieldEight

theorem root (k : Type*) [Field k] [CharP k 2] (card : Nat.card k = 8) :
    ∃ z : k, z^3 = z+1 := by
  classical
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  let _ := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at card
  obtain ⟨x,n,m⟩ : ∃ x : k, x ≠ 0 ∧ x ≠ 1 := by
    by_contra! g
    have t : Function.Injective (fun a : k => decide (a = 0)) := by
      intro a b e
      by_cases ha : a = 0
      · simp [ha] at e; exact ha.trans e.symm
      by_cases hb : b = 0
      · simp [ha,hb] at e
      exact (g a ha).trans (g b hb).symm
    have u := Fintype.card_le_of_injective _ t
    rw [card,Fintype.card_bool] at u
    omega
  have p := FiniteField.pow_card x
  rw [card] at p
  have two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have t : x * (x-1) * ((x^3-x-1) * (x^3-x^2-1)) = 0 := by
    calc
      _ = x^8 - x + 2 * (-x^7 + x^4) := by ring
      _ = 0 := by rw [p,two]; ring
  rcases mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (mul_ne_zero n (sub_ne_zero.mpr m))) with g|g
  · exact ⟨x,by linear_combination g⟩
  refine ⟨x⁻¹,?_⟩
  field_simp
  linear_combination -g - two * x^2

theorem concrete : ∃ z : GaloisField 2 3, z^3 = z+1 :=
  root _ (GaloisField.card 2 3 (by decide))

end LieCharTwo.FieldEight
