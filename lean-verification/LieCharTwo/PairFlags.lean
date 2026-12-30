import Mathlib

namespace LieCharTwo.PairFlags

open Finset

/- A singleton of length b is encoded by (0,b), a pair by (a,b) with 0 < a ≤ b. -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ)

def partner : Equiv.Perm (ι × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

def len (p : ι × Bool) := if p.2 then a p.1 else b p.1

def hit (x y i j : ℕ) : ℕ := if i < x ∧ j < y then 1 else 0

variable (k : Type*) [Field k]

/-- Entries outside the two flags are padded by zeros. -/
def paired (i j : ℕ) : Matrix (ι × Bool) (ι × Bool) k :=
  Matrix.reindex (Equiv.refl _) partner (Matrix.diagonal fun p =>
    if i < len a b p ∧ j < len a b (partner p) then 1 else 0)

noncomputable def profile (i j : ℕ) := (paired a b k i j).rank

omit [Fintype ι] in
theorem entry (i j : ℕ) (p q : ι × Bool) :
    paired a b k i j p q = if q = partner p ∧ i < len a b p ∧ j < len a b q then 1 else 0 := by
  by_cases h : q = partner p
  · subst q
    simp [paired, Matrix.reindex_apply, Matrix.submatrix_apply]
  · have g : p ≠ partner.symm q := fun he => h (by rw [he, Equiv.apply_symm_apply])
    simp [paired, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ g, h]

theorem profile_eq (i j : ℕ) : profile a b k i j =
    ∑ p, (hit (a p) (b p) i j + hit (b p) (a p) i j) := by
  classical
  rw [profile, paired, Matrix.rank_reindex, Matrix.rank_diagonal, Fintype.card_subtype]
  rw [← Nat.cast_id (Finset.card _), ← Finset.sum_boole, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_bool]
  simp [len, partner, hit]

def mult (i j : ℕ) := ∑ p, if a p = i ∧ b p = j then 1 else 0

def diff (r : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  r i j + r (i+1) (j+1) - (r (i+1) j + r i (j+1))

theorem rectangle (x y i j : ℕ) :
    hit x y i j + hit x y (i+1) (j+1) = hit x y (i+1) j + hit x y i (j+1) +
      (if x = i+1 ∧ y = j+1 then 1 else 0) := by
  unfold hit
  split_ifs <;> omega

theorem difference (i j : ℕ) : diff (profile a b k) i j =
    mult a b (i+1) (j+1) + mult a b (j+1) (i+1) := by
  unfold diff
  suffices h : profile a b k i j + profile a b k (i+1) (j+1) =
      profile a b k (i+1) j + profile a b k i (j+1) +
        (mult a b (i+1) (j+1) + mult a b (j+1) (i+1)) by omega
  simp only [profile_eq, mult, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have t := rectangle (a p) (b p) i j
  have u := rectangle (b p) (a p) i j
  simp only [and_comm (a := b p = i+1)] at u
  omega

theorem equal_lengths (i : ℕ) : diff (profile a b k) i i / 2 = mult a b (i+1) (i+1) := by
  rw [difference]
  omega

theorem distinct_lengths (h : ∀ p, a p ≤ b p) {i j : ℕ} (hij : i < j) :
    diff (profile a b k) i j = mult a b (i+1) (j+1) := by
  rw [difference, add_eq_left]
  apply sum_eq_zero
  intro p _
  have := h p
  split <;> omega

def lengths (i : ℕ) := if i = 0 then 0 else ∑ p, ((if a p = i then 1 else 0) + (if b p = i then 1 else 0))

theorem singleton_step (x y i : ℕ) (h : x ≤ y) :
    (if x = i+1 then 1 else 0) + (if y = i+1 then 1 else 0) +
      (hit x y (i+1) 0 + hit y x (i+1) 0) =
    (hit x y i 0 + hit y x i 0) + (if x = 0 ∧ y = i+1 then 1 else 0) := by
  unfold hit
  split_ifs <;> omega

theorem singles (h : ∀ p, a p ≤ b p) (i : ℕ) :
    lengths a b (i+1) + profile a b k (i+1) 0 - profile a b k i 0 = mult a b 0 (i+1) := by
  suffices g : lengths a b (i+1) + profile a b k (i+1) 0 =
      profile a b k i 0 + mult a b 0 (i+1) by omega
  simp only [lengths, Nat.succ_ne_zero, ite_false, profile_eq, mult, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => singleton_step _ _ _ (h p)

def decode (l : ℕ → ℕ) (r : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, j+1 => l (j+1) + r (j+1) 0 - r j 0
  | i+1, j+1 => if i < j then diff r i j else if i = j then diff r i i / 2 else 0

theorem recover (h : ∀ p, a p ≤ b p) (hp : ∀ p, 0 < b p) :
    decode (lengths a b) (profile a b k) = mult a b := by
  funext x y
  cases y with
  | zero =>
    rw [decode]
    symm
    apply sum_eq_zero
    intro p _
    have := hp p
    split <;> omega
  | succ j =>
    cases x with
    | zero => exact singles a b k h j
    | succ i =>
      rw [decode]
      split
      · exact distinct_lengths a b k h ‹_›
      split
      · subst j; exact equal_lengths a b k i
      symm
      apply sum_eq_zero
      intro p _
      have := h p
      split <;> omega

def groups := (univ : Finset ι).val.map fun p => (a p, b p)

omit [DecidableEq ι] in
theorem groups_count (x y : ℕ) : (groups a b).count (x,y) = mult a b x y := by
  rw [groups, Multiset.count_map, ← Finset.filter_val, mult, Finset.sum_boole, Nat.cast_id]
  change (univ.filter fun p => (x,y) = (a p,b p)).card = _
  congr 1
  ext p
  simp [eq_comm]

theorem complete {τ : Type*} [Fintype τ] [DecidableEq τ] (c d : τ → ℕ)
    (h : ∀ p, a p ≤ b p) (hp : ∀ p, 0 < b p)
    (g : ∀ p, c p ≤ d p) (gp : ∀ p, 0 < d p)
    (l : lengths a b = lengths c d) (r : profile a b k = profile c d k) :
    groups a b = groups c d := by
  rw [Multiset.ext]
  rintro ⟨x, y⟩
  rw [groups_count, groups_count, ← recover a b k h hp, ← recover c d k g gp, l, r]

end LieCharTwo.PairFlags
