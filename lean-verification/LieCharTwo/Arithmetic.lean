import Mathlib

namespace LieCharTwo

/-- The arithmetic endpoint of Note 22. The flag divisibility itself is a separate goal. -/
theorem flag_arithmetic {d : ℕ} (hp : 0 < d) (he : Even d) (hd : 2^(d/2) ∣ 2*d) :
    d = 2 ∨ d = 4 ∨ d = 8 := by
  have grow (m : ℕ) (hm : 5 ≤ m) : 4*m < 2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  obtain ⟨m, rfl⟩ := he
  rw [show (m + m) / 2 = m by omega] at hd
  have bound : m < 5 := by
    by_contra! h
    have := Nat.le_of_dvd (by omega : 0 < 2*(m+m)) hd
    have := grow m h
    omega
  interval_cases m <;> norm_num at *

/-- The eight admissible rows of the purely numerical test in Note 31. -/
def SectionRows : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {(2,1,0,0,1), (4,1,0,2,2), (4,2,0,0,2), (4,2,2,4,2),
   (8,2,0,4,8), (8,3,0,2,8), (8,4,0,0,8), (8,4,2,4,8)}

theorem section_rows (r t s : ℕ) :
    let j := r - 2*t + 2*s
    (r = 2 ∨ r = 4 ∨ r = 8) ∧ 1 ≤ t ∧ t ≤ r/2 ∧ s ≤ t ∧ s % 2 = 0 ∧
      2^(j/2) ∣ 2*t ∧ 2^(j/2) ∣ 2*s ↔ (r,t,s,j,2^(r/2-1)) ∈ SectionRows := by
  dsimp only
  constructor
  · rintro ⟨hr, ht, ht', hs, hpar, h1, h2⟩
    rcases hr with rfl | rfl | rfl <;> norm_num at ht' <;>
      interval_cases t <;> interval_cases s <;> first | decide | contradiction
  · simp only [SectionRows, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    intro h
    rcases h with h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl, rfl, _⟩ <;> decide

end LieCharTwo
