import LieCharTwo.PairMinor

namespace LieCharTwo.PackedEight

open PairMinor (F plus times val val_plus val_times)

/-- Bit j of the three words gives the coefficients of 1,z,z² in column j. -/
abbrev Row := ℕ × ℕ × ℕ

def code (a b c : Bool) : F :=
  if c then (if b then (if a then 7 else 6) else (if a then 5 else 4))
  else (if b then (if a then 3 else 2) else (if a then 1 else 0))

def get (v : Row) (j : ℕ) := code (v.1.testBit j) (v.2.1.testBit j) (v.2.2.testBit j)

def add (u v : Row) : Row := (u.1 ^^^ v.1, u.2.1 ^^^ v.2.1, u.2.2 ^^^ v.2.2)

def shift (v : Row) : Row := (v.2.2, v.1 ^^^ v.2.2, v.2.1)

def pick (b : Bool) (v : Row) : Row := if b then v else (0,0,0)

def scale (u : Row) (i : ℕ) (v : Row) :=
  add (pick (u.1.testBit i) v) (add (pick (u.2.1.testBit i) (shift v))
    (pick (u.2.2.testBit i) (shift (shift v))))

theorem get_add (u v : Row) (j : ℕ) : get (add u v) j = plus (get u j) (get v j) := by
  have tab : ∀ a b c d e f : Bool, code (a ^^ d) (b ^^ e) (c ^^ f) =
      plus (code a b c) (code d e f) := by decide +kernel
  simp only [get,add,Nat.testBit_xor,tab]

theorem get_shift (v : Row) (j : ℕ) : get (shift v) j = times 2 (get v j) := by
  have tab : ∀ a b c : Bool, code c (a ^^ c) b = times 2 (code a b c) := by decide +kernel
  simp only [get,shift,Nat.testBit_xor,tab]

theorem get_pick (a : Bool) (v : Row) (j : ℕ) :
    get (pick a v) j = if a then get v j else 0 := by
  cases a <;> simp [pick,get,code]

theorem get_scale (u v : Row) (i j : ℕ) : get (scale u i v) j = times (get u i) (get v j) := by
  have tab : ∀ (a b c : Bool) (x : F), plus (if a then x else 0)
      (plus (if b then times 2 x else 0) (if c then times 2 (times 2 x) else 0)) =
        times (code a b c) x := by decide +kernel
  simp only [scale,get_add,get_pick,get_shift,tab]
  rfl

variable {k : Type*} [Field k] [CharP k 2] (z : k) {n : ℕ} [NeZero n]

def mat (A : Fin n → Row) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => val z (get (A i) j.val)

def product (u : Row) (B : Fin n → Row) : ℕ → Row
  | 0 => (0,0,0)
  | r+1 => add (product u B r) (scale u r (B (Fin.ofNat n r)))

theorem product_val (hz : z^3 = z+1) (u : Row) (B : Fin n → Row) (r j : ℕ) :
    val z (get (product u B r) j) = ∑ i ∈ Finset.range r,
      val z (get u i) * val z (get (B (Fin.ofNat n i)) j) := by
  induction r with
  | zero => simp [product,get,code]; rfl
  | succ r ih => rw [product,get_add,get_scale,val_plus,val_times z hz,ih,Finset.sum_range_succ]

theorem mul (hz : z^3 = z+1) (A B : Fin n → Row) (i j : Fin n) :
    (mat z A * mat z B) i j = val z (get (product (A i) B n) j.val) := by
  rw [Matrix.mul_apply,product_val z hz,← Fin.sum_univ_eq_sum_range]
  simp only [Fin.ofNat_val_eq_self]
  rfl

theorem inverse (hz : z^3 = z+1) (V U : Fin n → Row)
    (h : ∀ i, product (V i) U n = (2^i.val,0,0)) : mat z V * mat z U = 1 := by
  ext i j
  rw [mul z hz,h,Matrix.one_apply]
  simp only [get,Nat.testBit_two_pow,Nat.zero_testBit,Fin.val_inj]
  by_cases e : i = j <;> simp [e,code] <;> rfl

theorem diagonalize (hz : z^3 = z+1) (V A : Fin n → Row) (d : Row)
    (h : ∀ i, product (V i) A n = scale d i.val (V i)) :
    mat z V * mat z A = Matrix.diagonal (fun i : Fin n => val z (get d i.val)) * mat z V := by
  ext i j
  rw [mul z hz,h,get_scale,val_times z hz,Matrix.diagonal_mul]
  rfl

theorem injective (hz : z^3 = z+1) : Function.Injective (val z) := by
  have inv : ∀ a b : F, a ≠ b → ∃ c : F, times (plus a b) c = 1 := by decide +kernel
  intro a b e
  by_contra ne
  obtain ⟨c,hc⟩ := inv a b ne
  have g := congrArg (val z) hc
  rw [val_times z hz,val_plus,e,CharTwo.add_self_eq_zero,zero_mul] at g
  exact zero_ne_one g

theorem eighth (hz : z^3 = z+1) (a : F) : (val z a)^8 = val z a := by
  have h : ∀ x : F, let y := times x x; let t := times y y; times t t = x := by decide +kernel
  have g := congrArg (val z) (h a)
  simp only [val_times z hz] at g
  convert g using 1
  ring

omit [CharP k 2] [NeZero n] in
theorem cycle {A V U : Matrix (Fin n) (Fin n) k} {d : Fin n → k}
    (inv : V * U = 1) (eq : V * A = Matrix.diagonal d * V) (e : ∀ i, d i ^ 8 = d i) :
    A ^ 8 = A := by
  have pow (r : ℕ) : V * A ^ r = Matrix.diagonal d ^ r * V := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,eq,mul_assoc]
  have t := pow 8
  rw [Matrix.diagonal_pow,show d ^ 8 = d from funext e,← eq] at t
  have g := congrArg (U * ·) t
  rwa [← mul_assoc,← mul_assoc,mul_eq_one_comm.mp inv,one_mul,one_mul] at g

omit [CharP k 2] [NeZero n] in
theorem rank_shift [DecidableEq k] {A V U : Matrix (Fin n) (Fin n) k} {d : Fin n → k}
    (inv : V * U = 1) (eq : V * A = Matrix.diagonal d * V) (t : k) :
    (A - t • (1 : Matrix (Fin n) (Fin n) k)).rank =
      (Finset.univ.filter fun i => d i ≠ t).card := by
  let X := A - t • (1 : Matrix (Fin n) (Fin n) k)
  let Y := Matrix.diagonal (fun i => d i - t)
  have g : V * X = Y * V := by
    unfold X Y
    rw [← Matrix.diagonal_sub,mul_sub,sub_mul,eq,← Matrix.smul_one_eq_diagonal,
      Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one]
  have a : X = U * (Y * V) := by rw [← g,← mul_assoc,mul_eq_one_comm.mp inv,one_mul]
  have b : Y = (V * X) * U := by rw [g,mul_assoc,inv,mul_one]
  have r : X.rank = Y.rank := by
    apply le_antisymm
    · rw [a]; exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    · rw [b]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  change X.rank = _
  rw [r,Matrix.rank_diagonal,Fintype.card_subtype]
  simp [sub_ne_zero]

open Polynomial in
theorem all_roots (hz : z^3 = z+1) (t : k) (ht : t^8 = t) : ∃ a : F, val z a = t := by
  classical
  let p := (X : k[X])^8 - X
  have deg : p.natDegree = 8 := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have ne : p ≠ 0 := by intro e; simp [e] at deg
  have mem (x : k) (hx : x^8 = x) : x ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots ne]
    simp [p,IsRoot,hx]
  have sub : Finset.univ.image (val z) ⊆ p.roots.toFinset := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact mem _ (eighth z hz i)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ (injective z hz),Finset.card_univ,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans deg.le))
  have h := mem t ht
  rw [← eq,Finset.mem_image] at h
  exact ⟨h.choose,h.choose_spec.2⟩

variable {L : Type*} [AddCommGroup L] [Module k L] [FiniteDimensional k L]

omit [CharP k 2] [NeZero n] in
theorem dimension (A : Module.End k L) (b : Module.Basis (Fin n) k L) (t : k) :
    (LinearMap.toMatrix b b A - t • (1 : Matrix (Fin n) (Fin n) k)).rank +
      Module.finrank k (Module.End.eigenspace A t) = n := by
  rw [Matrix.rank_eq_finrank_range_toLin _ b b,map_sub,map_smul,Matrix.toLin_toMatrix,
    Matrix.toLin_one]
  have e : Module.End.eigenspace A t = LinearMap.ker (A - t • LinearMap.id) := by
    ext x
    rw [Module.End.mem_eigenspace_iff,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
  rw [e,LinearMap.finrank_range_add_finrank_ker,Module.finrank_eq_card_basis b,Fintype.card_fin]

theorem profile (hz : z^3 = z+1) (V U B : Fin n → Row) (d : Row)
    (inv : ∀ i, product (V i) U n = (2^i.val,0,0))
    (ev : ∀ i, product (V i) B n = scale d i.val (V i))
    (A : Module.End k L) (b : Module.Basis (Fin n) k L)
    (h : LinearMap.toMatrix b b A = (mat z B).transpose) :
    A^8 = A ∧ ∀ a : F, Module.finrank k (Module.End.eigenspace A (val z a)) +
      (Finset.univ.filter fun i : Fin n => get d i.val ≠ a).card = n := by
  classical
  have left := inverse z hz V U inv
  have eig := diagonalize z hz V B d ev
  constructor
  · apply (LinearMap.toMatrix b b).injective
    rw [← LinearMap.toMatrix_pow,h,← Matrix.transpose_pow,cycle left eig (fun i => eighth z hz _)]
  · intro a
    have g := dimension A b (val z a)
    rw [h,← Matrix.rank_transpose,Matrix.transpose_sub,Matrix.transpose_transpose,
      Matrix.transpose_smul,Matrix.transpose_one,rank_shift left eig] at g
    simpa only [(injective z hz).ne_iff,add_comm] using g

end LieCharTwo.PackedEight
