import Mathlib

namespace LieCharTwo.Series

section Labels
variable {k : Type*} [Field k] [CharP k 2]

def poly (p : k × k) := p.2^2 + p.2 + p.1^2

theorem cancel (x : k) : x + x = 0 := by
  rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

theorem square_sum (x y : k) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_mul,add_zero]

/-- Note 144, §1. Coordinates (τ,σ) ↔ (a,b), including the missing axis. -/
def changeLabels (k : Type*) [Field k] [CharP k 2] : (k × k) ≃ (k × k) where
  toFun p := (p.2+p.1,poly p)
  invFun q := (q.2+q.1^2+q.1,q.2+q.1^2)
  left_inv := by
    rintro ⟨t,s⟩
    have e : s^2+s+t^2+(s+t)^2 = s := by
      rw [square_sum,show s^2+s+t^2+(s^2+t^2) = s+(s^2+s^2)+(t^2+t^2) by ac_rfl]
      simp [cancel]
    change (s^2+s+t^2+(s+t)^2+(s+t),s^2+s+t^2+(s+t)^2) = (t,s)
    rw [e,← add_assoc,cancel,zero_add]
  right_inv := by
    rintro ⟨a,b⟩
    change (b+a^2+(b+a^2+a),(b+a^2)^2+(b+a^2)+(b+a^2+a)^2) = (a,b)
    rw [← add_assoc,cancel,zero_add,square_sum (b+a^2) a]
    have f (x : k) : x^2+x+(x^2+a^2) = x+a^2 := by
      rw [show x^2+x+(x^2+a^2) = x^2+x^2+(x+a^2) by ac_rfl,cancel,zero_add]
    rw [f,add_assoc,cancel,add_zero]

def punctured (k : Type*) [Field k] [CharP k 2] :
    {p : k × k // poly p ≠ 0} ≃ k × {b : k // b ≠ 0} where
  toFun p := ((changeLabels k p).1,⟨poly p.val,p.2⟩)
  invFun q := ⟨(changeLabels k).symm (q.1,q.2.val),by
    change (changeLabels k ((changeLabels k).symm _)).2 ≠ 0
    rw [Equiv.apply_symm_apply]; exact q.2.2⟩
  left_inv p := Subtype.ext ((changeLabels k).symm_apply_apply p.val)
  right_inv q := by
    apply Prod.ext
    · have e := (changeLabels k).apply_symm_apply (q.1,q.2.val)
      exact congrArg (fun z : k × k => z.1) e
    · apply Subtype.ext
      have e := (changeLabels k).apply_symm_apply (q.1,q.2.val)
      exact congrArg (fun z : k × k => z.2) e

def axis (k : Type*) [Field k] [CharP k 2] : {p : k × k // poly p = 0} ≃ k where
  toFun p := (changeLabels k p).1
  invFun a := ⟨(changeLabels k).symm (a,0),by
    change (changeLabels k ((changeLabels k).symm _)).2 = 0
    rw [Equiv.apply_symm_apply]⟩
  left_inv p := by
    apply Subtype.ext
    change (changeLabels k).symm ((changeLabels k p).1,0) = p.val
    apply (changeLabels k).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl p.2.symm
  right_inv a := congrArg Prod.fst ((changeLabels k).apply_symm_apply (a,0))

theorem axis_label (a : k) : ((axis k).symm a).val = (a^2+a,a^2) := by
  change (0+a^2+a,0+a^2) = _
  simp

end Labels

/-- Five parts padded with zeros. Mark a length, never an occurrence of that length. -/
abbrev Mark (n : ℕ) := {p : ℕ × Multiset ℕ // 2 ≤ p.1 ∧ p.1 ∈ p.2 ∧ 1 ∈ p.2 ∧
  p.2.card = 5 ∧ p.2.sum + 2 = n}

abbrev Sol (n : ℕ) := {q : ℕ × ℕ × ℕ × ℕ // 5 + q.1 + q.2.1 + 2*q.2.2.1 + 3*q.2.2.2 = n}

def parts (b c d : ℕ) : Multiset ℕ := d ::ₘ (d+c) ::ₘ (d+c+b) ::ₘ 0

def mark {n : ℕ} (q : Sol n) : Mark n := by
  obtain ⟨⟨a,b,c,d⟩,h⟩ := q
  dsimp at h
  refine ⟨(a+2,(a+2) ::ₘ 1 ::ₘ parts b c d),by simp [parts]; omega⟩

theorem parts_inj {b c d x y z : ℕ} (e : parts b c d = parts x y z) :
    b = x ∧ c = y ∧ d = z := by
  have p : d ∈ parts x y z := by rw [← e]; simp [parts]
  have q : z ∈ parts b c d := by rw [e]; simp [parts]
  simp [parts] at p q
  have dz : d = z := by omega
  subst z
  have f := (Multiset.cons_inj_right d).mp e
  have r : d+c ∈ (d+y) ::ₘ (d+y+x) ::ₘ (0 : Multiset ℕ) := by rw [← f]; simp
  have s : d+y ∈ (d+c) ::ₘ (d+c+b) ::ₘ (0 : Multiset ℕ) := by rw [f]; simp
  have t := congrArg Multiset.sum e
  simp [parts] at r s t
  omega

theorem mark_injective (n : ℕ) : Function.Injective (mark (n := n)) := by
  rintro ⟨⟨a,b,c,d⟩,h⟩ ⟨⟨w,x,y,z⟩,g⟩ eq
  have e := congrArg Subtype.val eq
  change (a+2,(a+2) ::ₘ 1 ::ₘ parts b c d) = (w+2,(w+2) ::ₘ 1 ::ₘ parts x y z) at e
  have aw : a = w := Nat.add_right_cancel (congrArg Prod.fst e)
  subst w
  have f := (Multiset.cons_inj_right _).mp (Prod.mk.inj e).2
  obtain ⟨rfl,rfl,rfl⟩ := parts_inj ((Multiset.cons_inj_right _).mp f)
  rfl

theorem short_parts (s : Multiset ℕ) (h : s.card = 3) : ∃ b c d, s = parts b c d := by
  obtain ⟨d,y,z,e⟩ := List.length_eq_three.mp (show (s.sort (· ≤ ·)).length = 3 by simp [h])
  have t := s.pairwise_sort (· ≤ ·)
  have p := s.sort_eq (· ≤ ·)
  rw [e] at t p
  simp at t
  refine ⟨z-y,y-d,d,?_⟩
  unfold parts
  rw [show d+(y-d) = y by omega,show y+(z-y) = z by omega]
  exact p.symm

theorem mark_surjective (n : ℕ) : Function.Surjective (mark (n := n)) := by
  rintro ⟨⟨j,s⟩,hj,hj',h1,card,total⟩
  dsimp at hj hj' h1 card total
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hj'
  simp only [Multiset.mem_cons] at h1
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem (h1.resolve_left (by omega))
  simp at card
  obtain ⟨b,c,d,rfl⟩ := short_parts v (by omega)
  simp [parts] at total
  refine ⟨⟨(j-2,b,c,d),by dsimp; omega⟩,?_⟩
  apply Subtype.ext
  change (j-2+2,(j-2+2) ::ₘ 1 ::ₘ parts b c d) = (j,j ::ₘ 1 ::ₘ parts b c d)
  rw [Nat.sub_add_cancel hj]

theorem mark_bijective (n : ℕ) : Function.Bijective (mark (n := n)) :=
  ⟨mark_injective n,mark_surjective n⟩

/-- Fix d, then c, then b. The remaining variable a is determined. -/
abbrev Choices (n : ℕ) := Σ d : Fin (n/3+1), Σ c : Fin ((n-3*d.val)/2+1),
  Fin (n-3*d.val-2*c.val-4)

def solutions (n : ℕ) : Choices n ≃ Sol n where
  toFun := by
    rintro ⟨d,c,b⟩
    refine ⟨(n-5-b.val-2*c.val-3*d.val,b.val,c.val,d.val),?_⟩
    dsimp; omega
  invFun := by
    rintro ⟨⟨a,b,c,d⟩,h⟩
    dsimp at h
    exact ⟨⟨d,by omega⟩,⟨c,by dsimp; omega⟩,⟨b,by dsimp; omega⟩⟩
  left_inv := by rintro ⟨d,c,b⟩; rfl
  right_inv := by
    rintro ⟨⟨a,b,c,d⟩,h⟩
    dsimp at h
    apply Subtype.ext
    change (n-5-b-2*c-3*d,b,c,d) = (a,b,c,d)
    rw [show n-5-b-2*c-3*d = a by omega]

def step (w : ℕ) (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range (n/w+1), f (n-w*i)

def count := step 3 (step 2 (fun n => n-4))

theorem number (n : ℕ) : Nat.card (Mark n) = count n := by
  have e := (solutions n).trans (Equiv.ofBijective _ (mark_bijective n))
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card]
  simp only [Choices,Fintype.card_sigma,Fintype.card_fin,count,step,← Fin.sum_univ_eq_sum_range]

theorem small : (List.range 12).map (fun i => Nat.card (Mark (i+4))) =
    [0,1,2,4,7,11,16,23,31,41,53,67] := by
  simp only [number]
  decide +kernel

theorem recurrence {w : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (n : ℕ) :
    step w f (n+w) = step w f n + f (n+w) := by
  unfold step
  rw [Nat.add_div_right n hw,Finset.sum_range_succ']
  simp only [mul_zero,Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_succ, Nat.add_sub_add_right]

open PowerSeries

def gen (f : ℕ → ℕ) : PowerSeries ℤ := PowerSeries.mk (fun n => (f n : ℤ))

theorem diff_step {w : ℕ} (hw : 0 < w) (f : ℕ → ℕ) :
    gen (step w f) * (1-X^w) = gen f := by
  ext n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
  by_cases h : w ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [ite_eq_left h,Nat.add_sub_cancel]
    simp only [gen,coeff_mk,recurrence hw,Nat.cast_add,add_sub_cancel_left]
  · rw [ite_eq_right h]
    simp [gen,step,Nat.div_eq_of_lt (not_le.mp h)]

theorem numerator : gen (fun n => n-4) * (1-X)^2 = X^5 := by
  have h : gen (fun n => n-4) * (1-X^1) = gen (fun n => if 5 ≤ n then 1 else 0) := by
    ext n
    rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
    simp only [gen,coeff_mk]
    split_ifs <;> omega
  rw [← pow_one (X : PowerSeries ℤ),pow_two,← mul_assoc,h]
  ext n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',pow_one,coeff_X_pow]
  simp only [gen,coeff_mk]
  split_ifs <;> omega

/-- The generating function of marked partitions, with the denominator cleared. -/
theorem generating : gen (fun n => Nat.card (Mark n)) * ((1-X)^2*(1-X^2)*(1-X^3)) = X^5 := by
  rw [show (fun n => Nat.card (Mark n)) = count from funext number]
  unfold count
  rw [mul_comm _ (1-X^3),← mul_assoc,diff_step (by decide : 0 < 3),
    mul_comm _ (1-X^2),← mul_assoc,diff_step (by decide : 0 < 2),numerator]

/-- Error at most one for the quadratic inner sum. -/
theorem quadratic (n : ℕ) :
    let v := 4 * step 2 (fun i => i-4) (n+3)
    v ≤ n^2 ∧ n^2 ≤ v + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    have e := ih m (by omega)
    dsimp only at e ⊢
    rw [show m+2+3 = m+3+2 by omega,recurrence (by decide : 0 < 2),
      show (m+2)^2 = m^2+4*m+4 by ring]
    omega

/-- In particular, the number is n³/36 + O(n²), with a uniform explicit error. -/
theorem growth (n : ℕ) : 36 * Nat.card (Mark n) ≤ n^3 ∧
    n^3 ≤ 36 * Nat.card (Mark n) + 6*n^2 := by
  simp only [number,count]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 3
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    have t := ih m (by omega)
    have e := quadratic m
    dsimp only at e
    rw [recurrence (by decide : 0 < 3),show (m+3)^3 = m^3+9*m^2+27*m+27 by ring,
      show (m+3)^2 = m^2+6*m+9 by ring]
    omega

end LieCharTwo.Series
