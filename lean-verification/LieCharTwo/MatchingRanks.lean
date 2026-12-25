import Mathlib

namespace LieCharTwo.Matchings
open Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- Block number, with the marked position already split off. -/
def proj (b : ι → ℕ) (i : ℕ) : Matrix ι ι k := diagonal (fun u => if i ≤ b u then 1 else 0)

def cut (b : ι → ℕ) (M : Matrix ι ι k) (i j : ℕ) := proj b i * M * proj b j

def Upper (b : ι → ℕ) (g : Matrix ι ι k) := ∀ u v, b v < b u → g u v = 0

variable {b : ι → ℕ} {g M : Matrix ι ι k}

theorem cut_entry (b : ι → ℕ) (M : Matrix ι ι k) (i j : ℕ) (u v : ι) :
    cut b M i j u v = if i ≤ b u ∧ j ≤ b v then M u v else 0 := by
  simp [cut,proj,diagonal_mul,mul_diagonal]; split_ifs <;> simp_all

theorem upper (h : Upper b g) (i : ℕ) : proj b i * g * proj b i = proj b i * g := by
  ext u v
  simp [proj,mul_diagonal,diagonal_mul]
  intro x y; exact (h u v (by omega)).symm

theorem lower (h : Upper b g) (j : ℕ) : proj b j * gᵀ * proj b j = gᵀ * proj b j := by
  have t := congrArg transpose (upper h j)
  simpa [proj,mul_assoc] using t

theorem decrease (h : Upper b g) (M : Matrix ι ι k) (c : k) (i j : ℕ) :
    (cut b (c • (g * M * gᵀ)) i j).rank ≤ (cut b M i j).rank := by
  have eq : cut b (c • (g * M * gᵀ)) i j = (c • (proj b i * g)) * cut b M i j * (gᵀ * proj b j) := by
    rw [cut,cut,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc]
    rw [← mul_assoc (proj b i * g),← mul_assoc (proj b i * g),upper h]
    simp only [mul_assoc,← mul_assoc (proj b j) gᵀ,lower h]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem ranks {f : Matrix ι ι k} {c : k} (h : Upper b g) (t : Upper b f)
    (inv : f * g = 1) (nz : c ≠ 0) (M : Matrix ι ι k) (i j : ℕ) :
    (cut b (c • (g * M * gᵀ)) i j).rank = (cut b M i j).rank := by
  refine le_antisymm (decrease h M c i j) ?_
  have q := decrease t (c • (g * M * gᵀ)) c⁻¹ i j
  simpa [mul_smul_comm,smul_mul_assoc,← mul_assoc,inv,mul_assoc M,← transpose_mul,nz] using q

/-- Partial permutation matrices, including rectangular cuts of a matching. -/
def Partial (M : Matrix ι ι k) := ∀ u v, M u v ≠ 0 →
  M u v = 1 ∧ (∀ w, M u w ≠ 0 → v = w) ∧ ∀ w, M w v ≠ 0 → u = w

theorem partial_cut (h : Partial M) (b : ι → ℕ) (i j : ℕ) : Partial (cut b M i j) := by
  have a (u v) (q : cut b M i j u v ≠ 0) : cut b M i j u v = M u v := by
    rw [cut_entry] at *; split <;> simp_all
  intro u v q
  obtain ⟨e,r,s⟩ := h u v ((a u v q) ▸ q)
  exact ⟨(a u v q).trans e,fun w t => r w ((a u w t) ▸ t),fun w t => s w ((a w v t) ▸ t)⟩

variable [DecidableEq k]

def hits (M : Matrix ι ι k) := ∑ e : ι × ι, if M e.1 e.2 ≠ 0 then 1 else 0

theorem rank_hits (h : Partial M) : M.rank = hits M := by
  let J := {e : ι × ι // M e.1 e.2 ≠ 0}
  let r : J → ι := fun e => e.val.1
  let c : J → ι := fun e => e.val.2
  have p (e : J) : M (r e) (c e) ≠ 0 := e.property
  have eq : M.submatrix r c = 1 := by
    ext x y
    rw [submatrix_apply,Matrix.one_apply]
    split
    · subst y; exact (h _ _ (p x)).1
    · by_contra q
      exact ‹x ≠ y› (Subtype.ext (Prod.ext ((h _ _ q).2.2 _ (p y)) ((h _ _ (p x)).2.1 _ q)))
  have t : hits M = Fintype.card J := by
    rw [hits,Finset.sum_boole,Fintype.card_subtype]; rfl
  rw [t]
  apply le_antisymm
  · let A : Matrix ι J k := of fun u e => if u = r e then 1 else 0
    let B : Matrix J ι k := of fun e v => if c e = v then 1 else 0
    have g : M = A * B := by
      ext u v
      rw [Matrix.mul_apply]
      by_cases q : M u v = 0
      · rw [q]; symm; apply Finset.sum_eq_zero
        intro e _
        simp only [A,B,of_apply]
        split_ifs with a b
        · exact ((p e) (by rwa [← a,b])).elim
        all_goals simp
      let a : J := ⟨(u,v),q⟩
      rw [Finset.sum_eq_single a,(h u v q).1]
      · simp [A,B,r,c,a]
      · intro e _ ne
        simp only [A,B,of_apply]
        split_ifs with d f
        · exact (ne (Subtype.ext (Prod.ext d.symm f))).elim
        all_goals simp
      simp
    exact le_trans (le_of_eq (congrArg Matrix.rank g)) ((rank_mul_le_left A B).trans (rank_le_card_width A))
  · have l := rank_submatrix_le M r c
    rw [eq,rank_one] at l; exact l

def entries (b : ι → ℕ) (M : Matrix ι ι k) (i j : ℕ) :=
  ∑ e : ι × ι, if b e.1 = i ∧ b e.2 = j ∧ M e.1 e.2 ≠ 0 then 1 else 0

/-- Mixed finite difference, written additively over the naturals. -/
theorem difference (h : Partial M) (b : ι → ℕ) (i j : ℕ) :
    (cut b M i j).rank + (cut b M (i+1) (j+1)).rank =
      entries b M i j + (cut b M (i+1) j).rank + (cut b M i (j+1)).rank := by
  simp only [rank_hits (partial_cut h _ _ _),hits,entries,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  simp only [cut_entry]
  by_cases z : M x y = 0
  · simp [z]
  have t (P : Prop) [Decidable P] : (if P then M x y else 0) ≠ 0 ↔ P := by
    split <;> simp_all
  simp only [t]
  simp [z]
  split_ifs <;> omega

/-- Inside a diagonal block count just one of the two orientations. -/
def pairs [LinearOrder ι] (b : ι → ℕ) (M : Matrix ι ι k) (i j : ℕ) :=
  if i = j then ∑ x, ∑ y, if b x = i ∧ b y = i ∧ M x y ≠ 0 ∧ x < y then 1 else 0
  else entries b M i j

omit [DecidableEq ι] in
theorem diagonal_pairs [LinearOrder ι] (sym : ∀ x y, M x y = M y x)
    (alt : ∀ x, M x x = 0) (b : ι → ℕ) (i : ℕ) : entries b M i i = 2 * pairs b M i i := by
  rw [pairs,ite_eq_left rfl,two_mul,entries,Fintype.sum_prod_type]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · subst y; simp [alt]
  · simp [h,not_lt_of_ge h.le,sym y x,and_left_comm]

/-- Projectively congruent matchings have identical pair counts in every block. -/
theorem necessary [LinearOrder ι] {M' f : Matrix ι ι k} {c : k}
    (a : Partial M) (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0)
    (a' : Partial M') (s' : ∀ x y, M' x y = M' y x) (z' : ∀ x, M' x x = 0)
    (h : Upper b g) (t : Upper b f) (inv : f * g = 1) (nz : c ≠ 0)
    (e : M' = c • (g * M * gᵀ)) : pairs b M = pairs b M' := by
  have r (i j) : (cut b M' i j).rank = (cut b M i j).rank := by
    rw [e]; exact ranks h t inv nz M i j
  funext i j
  have d := difference a b i j
  have l := difference a' b i j
  simp only [r] at l
  have eq : entries b M i j = entries b M' i j := by omega
  by_cases q : i = j
  · subst j; rw [diagonal_pairs s z,diagonal_pairs s' z'] at eq; omega
  simp [pairs,q,eq]

end LieCharTwo.Matchings
