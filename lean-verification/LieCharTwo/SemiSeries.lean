import LieCharTwo.SemiCounts
import LieCharTwo.Series

namespace LieCharTwo.SemiCounts

open PowerSeries
open Series (gen step diff_step recurrence)

/-- Integer coefficient vectors, lowest degree first. -/
def plus : List ℤ → List ℤ → List ℤ
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q

def delay : ℕ → List ℤ → List ℤ
  | 0,p => p
  | i+1,p => 0 :: delay i p

noncomputable def readPoly : List ℤ → PowerSeries ℤ
  | [] => 0
  | a::p => C a + X * readPoly p

theorem readPoly_plus (p q : List ℤ) : readPoly (plus p q) = readPoly p + readPoly q := by
  induction p generalizing q with
  | nil => simp [plus,readPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,readPoly]
    | cons b q => rw [plus,readPoly,readPoly,readPoly,ih,map_add]; ring

theorem readPoly_neg (p : List ℤ) : readPoly (p.map Neg.neg) = -readPoly p := by
  induction p with
  | nil => simp [readPoly]
  | cons a p ih => simp only [List.map_cons,readPoly,ih,map_neg]; ring

theorem readPoly_delay (n : ℕ) (p : List ℤ) : readPoly (delay n p) = X^n * readPoly p := by
  induction n with
  | zero => simp [delay]
  | succ n ih => simp [delay,readPoly,ih,pow_succ]; ring

noncomputable def den : ℕ → PowerSeries ℤ
  | 0 => 1
  | n+1 => den n * (1-X^(n+1))

def vector (w : List ℕ → ℕ) : ℕ → List ℕ → List ℤ
  | 0,b => [w b.reverse]
  | n+1,b =>
    let p := vector w n (bump b)
    let q := vector w n (1::b)
    plus p (delay (n+1) (plus q (p.map Neg.neg)))

theorem walk_succ (w : List ℕ → ℕ) (n : ℕ) (b : List ℕ) (m : ℕ) :
    walk w (n+1) b m + walk w n (1::b) m =
      walk w n (bump b) m + step (n+1) (walk w n (1::b)) m := by
  have sum (k : ℕ) (f : ℕ → ℕ) : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
    rw [← sum_range,Finset.sum_range]
  rw [walk,sum,step,Finset.sum_range_succ',Finset.sum_range_succ']
  simp [next,add_left_comm,add_comm]

theorem gen_succ (w : List ℕ → ℕ) (n : ℕ) (b : List ℕ) :
    gen (walk w (n+1) b) = gen (walk w n (bump b)) +
      gen (step (n+1) (walk w n (1::b))) - gen (walk w n (1::b)) := by
  rw [eq_sub_iff_add_eq]
  ext m
  simp only [map_add,gen,coeff_mk,← Nat.cast_add,walk_succ]


theorem walk_series (w : List ℕ → ℕ) (n : ℕ) (b : List ℕ) :
    gen (walk w n b) * den n = readPoly (vector w n b) := by
  induction n generalizing b with
  | zero =>
    rw [den,mul_one,vector,readPoly,readPoly,mul_zero,add_zero]
    ext i
    rw [coeff_C]
    simp [gen,walk]
  | succ n ih =>
    rw [gen_succ,den,vector]
    simp only [readPoly_plus,readPoly_delay,readPoly_neg,← ih]
    have r := diff_step (w := n+1) (by omega) (walk w n (1::b))
    linear_combination den n * r

theorem shifted_series (n : ℕ) (f : ℕ → ℕ) : gen (shifted n f) = gen f * X^n := by
  ext i
  rw [coeff_mul_X_pow']
  simp [gen,shifted]

theorem count_series (w : List ℕ → ℕ) (s : ℕ) :
    gen (count w s) * den s = readPoly (vector w s []) * X^s := by
  rw [count,shifted_series,mul_right_comm,walk_series]

def coeffs : ℕ → List ℕ
  | 3 => [3,4,4,1]
  | 4 => [3,6,9,9,6,3]
  | 5 => [2,4,8,11,14,13,11,7,4,1]
  | 6 => [1,2,4,6,9,11,12,12,11,9,6,4,2,1]
  | _ => []

theorem readPoly_pad (p : List ℤ) (n : ℕ) :
    readPoly (p ++ List.replicate n 0) = readPoly p := by
  induction p with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,readPoly] at ih ⊢; exact ih
  | cons a p ih => simp only [List.cons_append,readPoly,ih]

set_option maxHeartbeats 5000000 in
theorem vectors {s : ℕ} (hs : 3 ≤ s) (ht : s ≤ 6) :
    vector (weight s) s [] = (coeffs s).map Int.ofNat ++
      List.replicate (s*(s+1)/2+1-(coeffs s).length) 0 := by
  interval_cases s <;> decide +kernel

theorem line_series {s : ℕ} (hs : 3 ≤ s) (ht : s ≤ 6) :
    gen (fun m => Nat.card (Line s m)) * den s = readPoly ((coeffs s).map Int.ofNat) * X^s := by
  simp only [line_card]
  rw [count_series,vectors hs ht,readPoly_pad]

end LieCharTwo.SemiCounts
