import LieCharTwo.PairMinor
import LieCharTwo.CentreBound

namespace LieCharTwo.CentreMinor

open PairMinor (F plus times val val_plus val_times)

abbrev I := Fin 28

variable {k : Type*} [Field k] [CharP k 2] (z : k)

/-- The first row selects coordinate (0,7). The other 27 are raw commutator equations.
Columns are pairs in lexicographic order, octal digits are field codes. -/
def data : I → ℕ :=
  ![0o0000001000000000000000000000, 0o3007003000540750060130000000, 0o0000004000700070000040000000,
    0o7057002400200120000120660057, 0o0050004400300030000040600007, 0o0017007700710070040170220034,
    0o4016007700720670030570200004, 0o0664555464763466375032330076, 0o0773316373775357573514066614,
    0o4123447256217111522663770015, 0o3516236267425112423051355715, 0o0160301010307546767650303340,
    0o1366451723672642426767537043, 0o3636230547526114114454253212, 0o0100420531211605667575003163,
    0o4517024761415350006026727276, 0o3207350605336167330431030212, 0o5151652313614534111111312212,
    0o0002567004711030000723000000, 0o4345436535074417454404536636, 0o4600027635715375750070036764,
    0o0007322001041031434132624424, 0o7616130207157452211155631621, 0o0003474007417064671036275575,
    0o7606333347452031532074430635, 0o3403421217517052061013201564, 0o0067103124770504143673025314,
    0o6307640427175067724041344327]

def inverse : I → ℕ :=
  ![0o0650413016667606665031666064, 0o0146575567640531474477120152, 0o0020564320362204003177763024,
    0o0363551044661410657265053175, 0o0627177515770547327163521615, 0o0200076015642570363703451631,
    0o1000000000000000000000000000, 0o0700661320362204003177763024, 0o0150762030431223566133232457,
    0o0426224233774206003612755552, 0o6104131376104300374317207565, 0o0321074437550346305561043156,
    0o0222645444021222532547254341, 0o0047650074443404446027444041, 0o6147463304764066427402277500,
    0o0671047201260420672103405260, 0o0316221447124402776226405624, 0o0121451607341245645175401640,
    0o0314654760732124424630260707, 0o0373012464731146132151503143, 0o1005446026110511245234020014,
    0o0162756712111600735230521231, 0o0621774723254470107723353616, 0o0237060056574363725360551605,
    0o0243365513725773061363240641, 0o0406641007242370234056573170, 0o0436055335066225244165715357,
    0o0744200163401044130666563346]

def entry (A : I → ℕ) (i j : I) : F := ⟨A i / 8 ^ (27-j.val) % 8, Nat.mod_lt _ (by decide)⟩

def dot (i j : I) : ℕ → F
  | 0 => 0
  | n+1 => plus (dot i j n)
      (times (entry inverse i (Fin.ofNat 28 n)) (entry data (Fin.ofNat 28 n) j))

set_option maxHeartbeats 16000000 in
theorem certificate : ∀ i j : I, dot i j 28 = if i = j then 1 else 0 := by
  decide +kernel

def matrix (A : I → ℕ) : Matrix I I k := Matrix.of fun i j => val z (entry A i j)

theorem dot_val (hz : z^3 = z+1) (i j : I) (n : ℕ) :
    val z (dot i j n) = ∑ r ∈ Finset.range n,
      matrix z inverse i (Fin.ofNat 28 r) * matrix z data (Fin.ofNat 28 r) j := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih => rw [dot, val_plus, val_times z hz, ih, Finset.sum_range_succ]; rfl

theorem left_inverse (hz : z^3 = z+1) : matrix z inverse * matrix z data = 1 := by
  ext i j
  have t := dot_val z hz i j 28
  rw [← Fin.sum_univ_eq_sum_range, certificate] at t
  simp only [Fin.ofNat_val_eq_self] at t
  rw [Matrix.mul_apply, ← t, Matrix.one_apply]
  split <;> rfl


def idx (i j : Fin 8) : I :=
  let a := min i.val j.val
  let b := max i.val j.val
  Fin.ofNat 28 (a * (15-a) / 2 + b - a - 1)

def expand (y : I → k) : Matrix (Fin 8) (Fin 8) k :=
  Matrix.of fun i j => if i = j then 0 else y (idx i j)

theorem column : ∀ i j : Fin 8,
    (if i = j then (0 : F) else entry inverse (idx i j) 0) =
      if i = CentreBound.swap.symm j then (![1,6,6,1,6,6,1,1] : Fin 8 → F) i else 0 := by
  decide +kernel

omit [CharP k 2] in
theorem generator : expand ((matrix z inverse).col 0) = CentreBound.form (z^2+z) := by
  ext i j
  change (if i = j then 0 else val z (entry inverse (idx i j) 0)) = _
  have t := congrArg (val z) (column i j)
  simp only [apply_ite (val z)] at t
  rw [show val z 0 = 0 from rfl] at t
  rw [t]
  simp only [CentreBound.form, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.diagonal_apply]
  split
  · fin_cases i <;> rfl
  · rfl

def passes (y : I → k) : Prop := ∀ i : I, i ≠ 0 → (matrix z data).mulVec y i = 0

theorem solve (hz : z^3 = z+1) (y : I → k) (h : passes z y) :
    ∃ c : k, y = c • (matrix z inverse).col 0 := by
  let v := (matrix z data).mulVec y
  have t : v = Pi.single 0 (v 0) := by
    funext i
    by_cases hi : i = 0
    · simp [hi]
    · rw [Pi.single_eq_of_ne hi]; exact h i hi
  have m : (matrix z inverse).mulVec v = y := by
    unfold v
    rw [Matrix.mulVec_mulVec, left_inverse z hz, Matrix.one_mulVec]
  refine ⟨v 0, ?_⟩
  rw [t, Matrix.mulVec_single] at m
  rw [← m]
  funext i
  exact mul_comm _ _

theorem bound (hz : z^3 = z+1) (p : ℕ) (W : Submodule k (Fin 8 → k))
    (dimW : Module.finrank k W = p - 2)
    (restrict : ∀ u ∈ W, ∀ v ∈ W, ∃ y, passes z y ∧ expand y = CentreBound.wedge u v) :
    p ≤ 3 := by
  have r : 2 < (CentreBound.form (z^2+z)).rank := by rw [(CentreBound.codes hz).1]; decide
  have d : Module.finrank k W ≤ 1 := by
    apply CentreBound.line_bound W _ r
    intro u hu v hv
    obtain ⟨y, hy, eq⟩ := restrict u hu v hv
    obtain ⟨c, rfl⟩ := solve z hz y hy
    refine ⟨c, ?_⟩
    rw [← eq, ← generator z]
    ext i j
    by_cases h : i = j <;> simp [expand, h]
  omega

theorem rank_selected (hz : z^3 = z+1) :
    ((matrix z data).submatrix (Fin.succ : Fin 27 → I) id).rank = 27 := by
  let A := (matrix z data).submatrix (Fin.succ : Fin 27 → I) id
  let B := (matrix z inverse).submatrix id (Fin.succ : Fin 27 → I)
  have t : matrix z data * matrix z inverse = 1 := mul_eq_one_comm.mp (left_inverse z hz)
  have h : A * B = 1 := by
    ext i j
    change (matrix z data * matrix z inverse) i.succ j.succ = _
    rw [t, Matrix.one_apply, Matrix.one_apply]
    simp
  have g := Matrix.rank_mul_le_left A B
  rw [h, Matrix.rank_one, Fintype.card_fin] at g
  exact le_antisymm (by simpa using A.rank_le_card_height) g

end LieCharTwo.CentreMinor
