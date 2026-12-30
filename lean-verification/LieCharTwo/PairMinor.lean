import Mathlib

namespace LieCharTwo.PairMinor

abbrev F := Fin 8
abbrev I := Fin 21

def plus : F → F → F :=
  ![![0,1,2,3,4,5,6,7], ![1,0,3,2,5,4,7,6], ![2,3,0,1,6,7,4,5], ![3,2,1,0,7,6,5,4],
    ![4,5,6,7,0,1,2,3], ![5,4,7,6,1,0,3,2], ![6,7,4,5,2,3,0,1], ![7,6,5,4,3,2,1,0]]

def times : F → F → F :=
  ![![0,0,0,0,0,0,0,0], ![0,1,2,3,4,5,6,7], ![0,2,4,6,3,1,7,5], ![0,3,6,5,7,4,1,2],
    ![0,4,3,7,6,2,5,1], ![0,5,1,4,2,7,3,6], ![0,6,7,1,5,3,2,4], ![0,7,5,2,1,6,4,3]]

variable {k : Type*} [Field k] [CharP k 2] (z : k)

def val : F → k := ![0, 1, z, z+1, z^2, z^2+1, z^2+z, z^2+z+1]

theorem two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2

set_option maxHeartbeats 2000000 in
theorem val_plus (i j : F) : val z (plus i j) = val z i + val z j := by
  fin_cases i <;> fin_cases j <;> simp [val, plus] <;> ring_nf <;> simp [two]

set_option maxHeartbeats 4000000 in
theorem val_times (hz : z^3 = z+1) (i j : F) : val z (times i j) = val z i * val z j := by
  have h4 : z^4 = z^2+z := by linear_combination z * hz
  have h3 : (3 : k) = 1 := by rw [show (3 : k) = 2+1 by norm_num, two, zero_add]
  fin_cases i <;> fin_cases j <;> simp [val, times] <;> ring_nf <;>
    simp [two, h3, hz, h4] <;> ring_nf <;> simp [two, h3]

/-- Each octal digit is one field element, starting at column zero. -/
def data : I → ℕ :=
  ![0o200425621000000000000, 0o024000044000000000000, 0o062002071000000000000,
    0o421414700000000000000, 0o762276200000000000000, 0o222141667000000000000,
    0o054630241000000000000, 0o762340777000000000000, 0o504421470000000000000,
    0o000000000200000000000, 0o000000000020000000000, 0o000000000002000000000,
    0o000000000000200000000, 0o000000000000020004000, 0o000000000000002000400,
    0o000000000000000200040, 0o000000000000000020004, 0o000000000100030007000,
    0o000000000010003000700, 0o000000000001000300070, 0o000000000000100030007]

def inverse : I → ℕ :=
  ![0o630272546000000000000, 0o126626656000000000000, 0o133132234000000000000,
    0o334670376000000000000, 0o423556463000000000000, 0o346367000000000000000,
    0o376714670000000000000, 0o126776231000000000000, 0o576557376000000000000,
    0o000000000500000000000, 0o000000000050000000000, 0o000000000005000000000,
    0o000000000000500000000, 0o000000000100060002000, 0o000000000010006000200,
    0o000000000001000600020, 0o000000000000100060002, 0o000000000500040001000,
    0o000000000050004000100, 0o000000000005000400010, 0o000000000000500040001]

def entry (A : I → ℕ) (i j : I) : F := ⟨A i / 8 ^ (20-j.val) % 8, Nat.mod_lt _ (by decide)⟩

def dot (i j : I) : ℕ → F
  | 0 => 0
  | n+1 => plus (dot i j n)
      (times (entry inverse i (Fin.ofNat 21 n)) (entry data (Fin.ofNat 21 n) j))

set_option maxHeartbeats 6000000 in
theorem certificate : ∀ i j : I, dot i j 21 = if i = j then 1 else 0 := by
  decide +kernel

def matrix (A : I → ℕ) : Matrix I I k := Matrix.of fun i j => val z (entry A i j)

theorem dot_val (hz : z^3 = z+1) (i j : I) (n : ℕ) :
    val z (dot i j n) = ∑ r ∈ Finset.range n,
      matrix z inverse i (Fin.ofNat 21 r) * matrix z data (Fin.ofNat 21 r) j := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih => rw [dot, val_plus, val_times z hz, ih, Finset.sum_range_succ]; rfl

theorem left_inverse (hz : z^3 = z+1) : matrix z inverse * matrix z data = 1 := by
  ext i j
  have t := dot_val z hz i j 21
  rw [← Fin.sum_univ_eq_sum_range, certificate] at t
  simp only [Fin.ofNat_val_eq_self] at t
  rw [Matrix.mul_apply, ← t, Matrix.one_apply]
  split <;> rfl

theorem rank_minor (hz : z^3 = z+1) : (matrix z data).rank = 21 := by
  have g := Matrix.rank_mul_le_right (matrix z inverse) (matrix z data)
  rw [left_inverse z hz, Matrix.rank_one, Fintype.card_fin] at g
  exact le_antisymm (by simpa [I] using (matrix z data).rank_le_card_width) g

def rows : I → Fin 122 := ![1,2,4,10,12,18,26,28,34,58,59,60,61,62,63,64,65,66,67,68,69]

def cols : I → Fin 122 × Fin 2 :=
  ![(2,0),(1,0),(1,1),(2,1),(4,1),(26,0),(4,0),(10,0),(10,1),
    (63,0),(62,0),(65,0),(64,0),(59,0),(58,0),(61,0),(60,0),(59,1),(58,1),(61,1),(60,1)]

theorem lower (hz : z^3 = z+1) (A : Matrix (Fin 122) (Fin 122 × Fin 2) k)
    (h : ∀ i j, A (rows i) (cols j) = val z (entry data i j)) : 21 ≤ A.rank := by
  have t : A.submatrix rows cols = matrix z data := by ext i j; exact h i j
  have g := A.rank_submatrix_le rows cols
  rwa [t, rank_minor z hz] at g

end LieCharTwo.PairMinor
