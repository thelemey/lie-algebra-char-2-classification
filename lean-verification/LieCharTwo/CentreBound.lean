import Mathlib

namespace LieCharTwo.CentreBound

open Module

variable {k ι : Type*} [Field k] [Fintype ι]

def wedge (u v : ι → k) : Matrix ι ι k := Matrix.of fun i j => u i * v j - u j * v i

theorem wedge_rank (u v : ι → k) : (wedge u v).rank ≤ 2 := by
  let A : Matrix ι (Fin 2) k := Matrix.of fun i => ![u i, v i]
  let B : Matrix (Fin 2) ι k := Matrix.of fun i j => ![v j, -u j] i
  have t : wedge u v = A * B := by
    ext i j
    simp [wedge, A, B, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [t]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

theorem line_bound (W : Submodule k (ι → k)) (A : Matrix ι ι k) (ha : 2 < A.rank)
    (h : ∀ u ∈ W, ∀ v ∈ W, ∃ t : k, wedge u v = t • A) : finrank k W ≤ 1 := by
  by_cases hn : ∃ u ∈ W, u ≠ 0
  · obtain ⟨u, hu, hne⟩ := hn
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hz
      exact hne (funext hz)
    have hs : W ≤ Submodule.span k {u} := by
      intro v hv
      obtain ⟨t, ht⟩ := h u hu v hv
      have tz : t = 0 := by
        by_contra ne
        have e : wedge (t⁻¹ • u) v = A := by
          calc
            _ = t⁻¹ • wedge u v := by ext; simp [wedge]; ring
            _ = A := by rw [ht, inv_smul_smul₀ ne]
        exact (not_le.mpr ha) (e ▸ wedge_rank (t⁻¹ • u) v)
      rw [tz, zero_smul] at ht
      refine Submodule.mem_span_singleton.mpr ⟨v i / u i, ?_⟩
      funext j
      have g : u i * v j - u j * v i = 0 := congrFun (congrFun ht i) j
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
      linear_combination -g
    exact (Submodule.finrank_mono hs).trans (finrank_span_singleton hne).le
  · push Not at hn
    have g : W = ⊥ := by ext u; exact ⟨hn u, fun hu => by change u = 0 at hu; rw [hu]; exact W.zero_mem⟩
    rw [g, finrank_bot]
    decide

abbrev I := Fin 8

def swap : Equiv.Perm I where
  toFun := ![7,5,4,6,2,1,3,0]
  invFun := ![7,5,4,6,2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def form (c : k) : Matrix I I k := Matrix.reindex (Equiv.refl _) swap
  (Matrix.diagonal ![1,c,c,1,c,c,1,1])

theorem full {c : k} (hc : c ≠ 0) : (form c).rank = 8 := by
  classical
  rw [form, Matrix.rank_reindex, Matrix.rank_diagonal, Fintype.card_subtype]
  have t : ∀ i : I, (![1,c,c,1,c,c,1,1] : I → k) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hc]
  rw [Finset.filter_true_of_mem (fun i _ => t i), Finset.card_univ, Fintype.card_fin]

def quadric (c : k) (v : I → k) :=
  v 0 * v 7 + c * v 1 * v 5 + c * v 2 * v 4 + v 3 * v 6

theorem polarization (c : k) (u v : I → k) :
    quadric c (u+v) - quadric c u - quadric c v =
      ∑ i, u i * ((form c).mulVec v) i := by
  simp [quadric, form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.reindex_apply, Matrix.submatrix_apply, swap, Matrix.diagonal_apply]
  ring

variable [CharP k 2] {z : k}

theorem codes (hz : z^3 = z+1) : (form (z^2+z)).rank = 8 ∧ (form (z+1)).rank = 8 := by
  have t : z * (z^2 + z) + (z^2 + z) = 1 := by
    linear_combination (norm := ring_nf) hz
    simp [show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2]
  have h : z^2 + z ≠ 0 := by intro e; rw [e, mul_zero, zero_add] at t; exact zero_ne_one t
  exact ⟨full h, full (fun e => h (by rw [show z^2 + z = z * (z+1) by ring, e, mul_zero]))⟩

variable {V D : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup D] [Module k D]

/-- The linear test is on bivector coordinates. Its construction from tori is a separate input. -/
theorem bound (hz : z^3 = z+1) (p : ℕ) (W : Submodule k (I → k))
    (dimW : finrank k W = p - 2) (test : V →ₗ[k] D) (coords : V →ₗ[k] Matrix I I k)
    (dimV : finrank k V = 28) (rankTest : finrank k (LinearMap.range test) = 27)
    (g : V) (hg : g ∈ LinearMap.ker test) (hg0 : g ≠ 0) (hc : coords g = form (z^2+z))
    (h : ∀ u ∈ W, ∀ v ∈ W, ∃ t ∈ LinearMap.ker test, coords t = wedge u v) : p ≤ 3 := by
  have dim := LinearMap.finrank_range_add_finrank_ker test
  have hk : LinearMap.ker test = Submodule.span k {g} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg))
    rw [finrank_span_singleton hg0]
    omega
  have r : 2 < (form (z^2+z)).rank := by rw [(codes hz).1]; decide
  have w : finrank k W ≤ 1 := by
    apply line_bound W _ r
    intro u hu v hv
    obtain ⟨t, ht, eq⟩ := h u hu v hv
    rw [hk, Submodule.mem_span_singleton] at ht
    obtain ⟨c, rfl⟩ := ht
    exact ⟨c, by rw [← eq, map_smul, hc]⟩
  omega

end LieCharTwo.CentreBound
