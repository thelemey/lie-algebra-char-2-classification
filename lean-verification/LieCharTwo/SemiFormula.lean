import LieCharTwo.SemiSeries

namespace LieCharTwo.SemiCounts

open PowerSeries
open Series (gen step diff_step recurrence)

theorem den_const (s : ℕ) : constantCoeff (den s) = 1 := by
  induction s with
  | zero => simp [den]
  | succ s ih => simp [den,ih]

theorem unique_series {s : ℕ} {f g : ℕ → ℕ} (h : gen f * den s = gen g * den s) : f = g := by
  have hn : den s ≠ 0 := by
    intro hz
    have he := den_const s
    simp [hz] at he
  funext n
  have e := congrArg (coeff n) (mul_right_cancel₀ hn h)
  simpa [gen] using e

def tailOne (d m : ℕ) := if d ≤ m then 1 else 0

theorem tail_series (d : ℕ) : gen (tailOne d) * (1-X^1) = X^d := by
  ext m
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',coeff_X_pow]
  simp only [gen,coeff_mk,tailOne]
  split_ifs <;> norm_num <;> omega

theorem ramp_series (d : ℕ) : gen (fun m => m-d) * (1-X^1) = gen (tailOne (d+1)) := by
  ext m
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
  simp only [gen,coeff_mk,tailOne]
  split_ifs <;> omega

def quarter (m : ℕ) := (m-1)^2 / 4

theorem quarter_step (m : ℕ) : quarter (m+2) = quarter m + m := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold quarter
    rw [show m.succ+2-1 = m+2 by omega,Nat.succ_sub_one,
      show (m+2)^2 = m^2+4*(m+1) by ring,Nat.add_mul_div_left _ _ (by decide)]

theorem quarter_series : gen quarter * (1-X^2) = gen (fun m => m-2) := by
  ext m
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
  simp only [gen,coeff_mk]
  by_cases h : 2 ≤ m
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [ite_eq_left h,quarter_step,Nat.add_sub_cancel]
    omega
  · rw [ite_eq_right h]
    interval_cases m <;> rfl

theorem one_count : count List.length 1 = tailOne 1 := by
  apply unique_series (s := 1)
  rw [count_series,show vector List.length 1 [] = [1,0] by decide +kernel]
  rw [den,den,one_mul,tail_series]
  simp [readPoly]

theorem two_count : count List.length 2 = fun m => m-1 := by
  apply unique_series (s := 2)
  rw [count_series,show vector List.length 2 [] = [1,1,0,0] by decide +kernel]
  have t : den 2 = (1-X^1)*(1-X^1)*(1+X) := by simp [den]; ring
  rw [t,← mul_assoc,← mul_assoc,ramp_series,tail_series]
  simp [readPoly]
  ring

theorem three_count : count List.length 3 = quarter := by
  apply unique_series (s := 3)
  rw [count_series,show vector List.length 3 [] = [1,1,1,0,0,0,0] by decide +kernel]
  have t : den 3 = (1-X^2)*(1-X^1)*(1-X^1)*(1+X+X^2) := by simp [den]; ring
  rw [t,← mul_assoc,← mul_assoc,← mul_assoc,quarter_series,ramp_series,tail_series]
  simp [readPoly]
  ring

theorem boundary_formula (m : ℕ) : boundary m = 2*m-1 + (m-1)^2/4 := by
  rw [boundary,one_count,two_count,three_count,quarter,tailOne]
  dsimp only
  split <;> omega

theorem den_unit (s : ℕ) : IsUnit (den s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,den_const]
  exact isUnit_one

/-- P_s / D_s over the integers. -/
noncomputable def fraction (s : ℕ) : PowerSeries ℤ :=
  readPoly ((coeffs s).map Int.ofNat) * X^s * ((den_unit s).unit⁻¹).val

theorem fraction_eq {s : ℕ} (hs : 3 ≤ s) (ht : s ≤ 6) :
    fraction s = gen (fun m => Nat.card (Line s m)) := by
  rw [fraction,← line_series hs ht,mul_assoc,show den s * ((den_unit s).unit⁻¹).val = 1 from
    Units.mul_inv (den_unit s).unit,mul_one]

theorem formula (m : ℕ) :
    (Nat.card (All m) : ℤ) = ↑(2*m-1 + (m-1)^2/4 : ℕ) +
      coeff m (fraction 3 + fraction 4 + fraction 5 + fraction 6) := by
  rw [total_card,total,boundary_formula]
  rw [fraction_eq (s := 3) (by decide) (by decide)]
  rw [fraction_eq (s := 4) (by decide) (by decide)]
  rw [fraction_eq (s := 5) (by decide) (by decide)]
  rw [fraction_eq (s := 6) (by decide) (by decide)]
  simp only [map_add,gen,coeff_mk,line_card,Nat.cast_add]
  ring

end LieCharTwo.SemiCounts
