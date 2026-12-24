import Mathlib

namespace LieCharTwo
open Module LinearMap
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]

omit [FiniteDimensional k W] in
theorem stable_power (T : End k V) : ∃ n : ℕ, ker (T^(n+1)) ≤ ker (T^n) := by
  by_contra! h
  have grow (n : ℕ) : n ≤ finrank k (ker (T^n)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have lt : ker (T^n) < ker (T^(n+1)) := by
        refine lt_of_le_not_ge ?_ (h n)
        intro x hx
        rw [mem_ker, pow_succ', mul_apply_eq_comp, mem_ker.mp hx, map_zero]
      exact ih.trans_lt (Submodule.finrank_lt_finrank_of_lt lt)
  exact (Nat.not_succ_le_self _) ((grow (finrank k V + 1)).trans (Submodule.finrank_le _))

/-- Two odd operators whose anticommutator is the identity force equal dimensions.
Use E on the stable image of Q E, and F on the generalized zero space. -/
theorem odd_pair_le (E F : V →ₗ[k] W) (P Q : W →ₗ[k] V)
    (hv : ∀ x, P (F x) + Q (E x) = x) (hw : ∀ y, E (Q y) + F (P y) = y) :
    finrank k V ≤ finrank k W := by
  let T := Q.comp E
  let S := E.comp Q
  have comm (A : V →ₗ[k] W) (h : ∀ x, A (T x) = S (A x)) (x : V) (n : ℕ) :
      A ((T^n) x) = (S^n) (A x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ' S, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  have he := comm E (fun _ => rfl)
  have hf := comm F (by
    intro x
    have g := congrArg F (hv x)
    rw [map_add, add_comm] at g
    exact add_right_cancel (g.trans (hw (F x)).symm))
  obtain ⟨n,hn⟩ := stable_power T
  have ir : finrank k (range (T^n)) ≤ finrank k (range (S^n)) := by
    let e := E.restrict (p := range (T^n)) (q := range (S^n)) (by
      rintro _ ⟨x,rfl⟩; exact ⟨E x, (he x n).symm⟩)
    apply finrank_le_finrank_of_injective (f := e)
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨_,x,rfl⟩ hx
    have a : E ((T^n) x) = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    apply mem_ker.mp (hn (x := x) ?_)
    rw [mem_ker, pow_succ', mul_apply_eq_comp]
    change Q (E _) = 0
    rw [a, map_zero]
  have ik : finrank k (ker (T^n)) ≤ finrank k (ker (S^n)) := by
    let f := F.restrict (p := ker (T^n)) (q := ker (S^n)) (by
      intro x hx; rw [mem_ker, ← hf, mem_ker.mp hx, map_zero])
    apply finrank_le_finrank_of_injective (f := f)
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have a : F x = 0 := congrArg Subtype.val hx
    have t : T x = x := by simpa [a,T] using hv x
    have fix (m : ℕ) : (T^m) x = x := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, t]
    exact Subtype.ext ((fix n).symm.trans x.2)
  exact (T^n).finrank_range_add_finrank_ker ▸ (S^n).finrank_range_add_finrank_ker ▸ Nat.add_le_add ir ik

theorem odd_pair_eq (E F : V →ₗ[k] W) (P Q : W →ₗ[k] V)
    (hv : ∀ x, P (F x) + Q (E x) = x) (hw : ∀ y, E (Q y) + F (P y) = y) :
    finrank k V = finrank k W :=
  le_antisymm (odd_pair_le E F P Q hv hw) (odd_pair_le P Q E F hw hv)

end LieCharTwo
