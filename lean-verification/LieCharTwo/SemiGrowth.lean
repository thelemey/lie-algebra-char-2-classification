import LieCharTwo.SemiFormula

namespace LieCharTwo.SemiCounts

open PowerSeries
open Series (gen step diff_step recurrence)

/-- Cumulative coefficients before applying the factors of weights 2,3,... -/
def partialSum : List ℕ → ℕ → ℕ
  | [],_ => 0
  | a::p,m => a + shifted 1 (partialSum p) m

theorem partial_bound (p : List ℕ) (n : ℕ) : partialSum p n ≤ p.sum ∧
    (p.length ≤ n+1 → partialSum p n = p.sum) := by
  induction p generalizing n with
  | nil => simp [partialSum]
  | cons a p ih =>
    cases n with
    | zero => simp [partialSum,shifted]; intro h; simp [h]
    | succ n => simp [partialSum,shifted,(ih n).1]; exact (ih n).2

theorem partial_series (p : List ℕ) :
    gen (partialSum p) * den 1 = readPoly (p.map Int.ofNat) := by
  induction p with
  | nil =>
    have hz : gen (partialSum []) = 0 := by ext; simp [gen,partialSum]
    simp [hz,readPoly]
  | cons a p ih =>
    have h : gen (partialSum (a::p)) = C (a : ℤ) * gen (tailOne 0) + gen (shifted 1 (partialSum p)) := by
      ext i
      rw [map_add,coeff_C_mul]
      simp [gen,partialSum,tailOne]
    have z : gen (tailOne 0) * den 1 = 1 := by
      rw [den,den,one_mul,tail_series,pow_zero]
    rw [h,shifted_series,add_mul,mul_assoc,z,mul_right_comm _ _ (den 1),ih]
    simp [readPoly,mul_comm]

def tower (p : List ℕ) : ℕ → ℕ → ℕ
  | 0 => partialSum p
  | k+1 => step (k+2) (tower p k)

theorem tower_series (p : List ℕ) (k : ℕ) :
    gen (tower p k) * den (k+1) = readPoly (p.map Int.ofNat) := by
  induction k with
  | zero => exact partial_series p
  | succ k ih =>
    rw [tower,den,mul_comm (den _),← mul_assoc,diff_step (by omega),ih]

theorem line_tower {k : ℕ} (h : 2 ≤ k) (t : k ≤ 5) :
    count (weight (k+1)) (k+1) = shifted (k+1) (tower (coeffs (k+1)) k) := by
  apply unique_series (s := k+1)
  rw [count_series,vectors (by omega) (by omega),readPoly_pad,shifted_series,
    mul_right_comm (gen _),tower_series]

theorem pow_bounds (x h k : ℕ) :
    x^(k+1) + (k+1)*h*x^k ≤ (x+h)^(k+1) ∧
    (x+h)^(k+1) ≤ x^(k+1) + (k+1)*h*(x+h)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := Nat.pow_le_pow_left (Nat.le_add_right x h) (k+1)
    constructor
    · calc
        _ = (x^(k+1) + (k+1)*h*x^k)*x + h*x^(k+1) := by ring
        _ ≤ (x+h)^(k+1)*x + h*(x+h)^(k+1) := by gcongr; exact ih.1
        _ = _ := by ring
    · calc
        _ = (x+h)^(k+1)*(x+h) := by ring
        _ ≤ (x^(k+1)+(k+1)*h*(x+h)^k)*(x+h) := by gcongr; exact ih.2
        _ = x^(k+1)*h + (x^(k+2)+(k+1)*h*(x+h)^(k+1)) := by ring
        _ ≤ (x+h)^(k+1)*h + (x^(k+2)+(k+1)*h*(x+h)^(k+1)) := by gcongr
        _ = _ := by ring

theorem step_lower {w k a A W : ℕ} (hw : 0 < w) {f : ℕ → ℕ}
    (lo : ∀ n, W*n^k ≤ A*f (n+a)) (n : ℕ) :
    W*n^(k+1) ≤ (k+1)*w*A*step w f (n+a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < w
    · have h₀ : f (n+a) ≤ step w f (n+a) := by
        unfold step
        simpa using Finset.single_le_sum (f := fun i => f (n+a-w*i))
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos ((n+a)/w)))
      have hn : n ≤ (k+1)*w := by rw [Nat.succ_mul]; omega
      calc
        _ = n*(W*n^k) := by ring
        _ ≤ (k+1)*w*(A*f (n+a)) := Nat.mul_le_mul hn (lo n)
        _ ≤ (k+1)*w*(A*step w f (n+a)) := by gcongr
        _ = _ := by ring
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    rw [add_right_comm m w a,recurrence hw]
    have hp := Nat.mul_le_mul_left W (pow_bounds m w k).2
    have hl := Nat.mul_le_mul_left ((k+1)*w) (lo (m+w))
    rw [add_right_comm m a w]
    linarith only [hp,hl,ih m (by omega)]

theorem step_upper {w k b A W : ℕ} (hw : 0 < w) {f : ℕ → ℕ}
    (hi : ∀ n, A*f n ≤ W*(n+b)^k) (n : ℕ) :
    (k+1)*w*A*step w f n ≤ W*(n+(b+w))^(k+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hp := Nat.mul_le_mul_left W (pow_bounds (n+b) w k).1
    have hl := Nat.mul_le_mul_left ((k+1)*w) (hi n)
    rw [← add_assoc]
    by_cases h : n < w
    · have h₀ : step w f n = f n := by simp [step,Nat.div_eq_of_lt h]
      rw [h₀]
      linarith only [hp,hl,Nat.zero_le (W*(n+b)^(k+1))]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    rw [recurrence hw]
    have hm := ih m (by omega)
    rw [show m+(b+w) = m+w+b by omega] at hm
    linarith only [hp,hl,hm]

def scale : ℕ → ℕ
  | 0 => 1
  | k+1 => (k+1)*(k+2)*scale k

def offset : ℕ → ℕ
  | 0 => 0
  | k+1 => offset k + (k+2)

theorem tower_bounds (p : List ℕ) (k : ℕ) :
    (∀ n, p.sum*n^k ≤ scale k * tower p k (n+(p.length-1))) ∧
    (∀ n, scale k * tower p k n ≤ p.sum*(n+offset k)^k) := by
  induction k with
  | zero =>
    constructor
    · intro n
      simp only [scale,tower,one_mul,pow_zero,mul_one]
      exact ((partial_bound p _).2 (by omega)).ge
    · intro n
      simpa only [scale,tower,one_mul,pow_zero,mul_one] using (partial_bound p n).1
  | succ k ih =>
    simp only [scale,tower,offset]
    exact ⟨step_lower (by omega) ih.1,step_upper (by omega) ih.2⟩

theorem line_upper {k m : ℕ} (h : 2 ≤ k) (t : k ≤ 5) (hm : k+1 ≤ m) :
    scale k * count (weight (k+1)) (k+1) m ≤ (coeffs (k+1)).sum*(m+14)^k := by
  rw [line_tower h t,shifted,ite_eq_left hm]
  apply le_trans ((tower_bounds _ _).2 _)
  have he : offset k ≤ k+1+14 := by interval_cases k <;> decide
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)

theorem six_lower {m : ℕ} (hm : 19 ≤ m) : (m-19)^5 ≤ 960*count (weight 6) 6 m := by
  have t := (tower_bounds (coeffs 6) 5).1 (m-19)
  change 90*(m-19)^5 ≤ 86400*tower (coeffs 6) 5 (m-19+13) at t
  rw [show m-19+13 = m-6 by omega] at t
  rw [line_tower (k := 5) (by decide) (by decide),shifted,ite_eq_left (by omega)]
  change (m-19)^5 ≤ 960*tower (coeffs 6) 5 (m-6)
  omega

theorem estimate {m : ℕ} (hm : 100 ≤ m) :
    m^5 ≤ 960*Nat.card (All m) + 95*m^4 ∧ 960*Nat.card (All m) ≤ m^5 + 192*m^4 := by
  rw [total_card,total,boundary_formula]
  constructor
  · have h := (pow_bounds (m-19) 19 4).2
    rw [Nat.sub_add_cancel (by omega)] at h
    change m^5 ≤ (m-19)^5 + 95*m^4 at h
    have hl := six_lower (m := m) (by omega)
    omega
  have h3 := line_upper (k := 2) (m := m) (by decide) (by decide) (by omega)
  change 12*count (weight 3) 3 m ≤ 12*(m+14)^2 at h3
  have h4 := line_upper (k := 3) (m := m) (by decide) (by decide) (by omega)
  change 144*count (weight 4) 4 m ≤ 36*(m+14)^3 at h4
  have h5 := line_upper (k := 4) (m := m) (by decide) (by decide) (by omega)
  change 2880*count (weight 5) 5 m ≤ 75*(m+14)^4 at h5
  have h6 := line_upper (k := 5) (m := m) (by decide) (by decide) (by omega)
  change 86400*count (weight 6) 6 m ≤ 90*(m+14)^5 at h6
  have hb : 2*m-1 + (m-1)^2/4 ≤ (m+14)^2 := by
    have ht := Nat.pow_le_pow_left (Nat.sub_le m 1) 2
    rw [show (m+14)^2 = m^2+28*m+196 by ring]
    omega
  have t2 : 100*(m+14)^2 ≤ (m+14)^3 := by
    rw [pow_succ' _ 2]; gcongr; omega
  have t3 : 100*(m+14)^3 ≤ (m+14)^4 := by
    rw [pow_succ' _ 3]; gcongr; omega
  have t4 : 4*(m+14)^4 ≤ 7*m^4 := by
    have h := Nat.pow_le_pow_left (show 7*(m+14) ≤ 8*m by omega) 4
    rw [mul_pow,mul_pow] at h
    omega
  have t5 : (m+14)^5 ≤ m^5+70*(m+14)^4 := (pow_bounds m 14 4).2
  omega

open Asymptotics Filter

theorem asymptotic :
    (fun m : ℕ => (Nat.card (All m) : ℝ) - (m : ℝ)^5/960) =O[atTop] (fun m => (m : ℝ)^4) := by
  refine isBigO_iff.mpr ⟨1/5, ?_⟩
  filter_upwards [eventually_ge_atTop 100] with m hm
  obtain ⟨l,u⟩ := estimate hm
  have hl : (m : ℝ)^5 ≤ 960*(Nat.card (All m) : ℝ) + 95*(m : ℝ)^4 := by exact_mod_cast l
  have hu : 960*(Nat.card (All m) : ℝ) ≤ (m : ℝ)^5 + 192*(m : ℝ)^4 := by exact_mod_cast u
  simp only [Real.norm_eq_abs,abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ)^4 by positivity)]
  rw [abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ (m : ℝ)^4 by positivity]

end LieCharTwo.SemiCounts
