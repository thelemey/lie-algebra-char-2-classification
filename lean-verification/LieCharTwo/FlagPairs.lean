import Mathlib

namespace LieCharTwo
open Module LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m : ℕ}

/-- Note 22 (1), with no relations imposed below the diagonal or among the F's. -/
def FlagPairs (E F : Fin m → End k V) : Prop :=
  ∀ i j, i ≤ j → ∀ x, E i (E j x) = E j (E i x) ∧
    E i (F j x) = F j (E i x) + if i = j then x else 0

variable {E F : Fin m → End k V}

theorem FlagPairs.restrict (h : FlagPairs E F) (U : Submodule k V)
    (he : ∀ i, ∀ x ∈ U, E i x ∈ U) (hf : ∀ i, ∀ x ∈ U, F i x ∈ U) :
    FlagPairs (fun i => (E i).restrict (he i)) (fun i => (F i).restrict (hf i)) := by
  intro i j hij x
  obtain ⟨a,b⟩ := h i j hij x
  refine ⟨Subtype.ext a, Subtype.ext ?_⟩
  split_ifs at b ⊢ <;> exact b

/-- In characteristic two D² commutes with F. For the dimension identity itself,
only the section F of D over ker D is needed. -/
theorem dim_split_square [FiniteDimensional k V] (D F : End k V)
    (h : ∀ x, D (F x) = F (D x) + x) :
    finrank k V = finrank k (range (D.comp D)) + 2 * finrank k (ker D) := by
  let K := ker D
  let Q := ker (D.comp D)
  have sec (x : K) : D (F x) = x := by rw [h, show D x = 0 from x.2, map_zero, zero_add]
  let e : (K × K) →ₗ[k] Q :=
    (K.subtype.coprod (F.comp K.subtype)).codRestrict Q (by
      intro x
      change D (D (x.1 + F x.2)) = 0
      rw [map_add, sec, show D x.1 = 0 from x.1.2, zero_add]
      exact x.2.2)
  have bij : Function.Bijective e := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ hxy
      have hy : (x : V) + F y = 0 := congrArg Subtype.val hxy
      have g := congrArg D hy
      rw [map_add, sec, show D x = 0 from x.2, zero_add, map_zero] at g
      have z : y = 0 := Subtype.ext g
      subst y
      exact Prod.ext (Subtype.ext (by simpa using hy)) rfl
    · intro x
      let y : K := ⟨D x, x.2⟩
      refine ⟨(⟨x.val - F y, ?_⟩, y), Subtype.ext (sub_add_cancel _ _)⟩
      change D (x.val - F y) = 0
      rw [map_sub, sec]; exact sub_self _
  have hd := (LinearEquiv.ofBijective e bij).finrank_eq
  rw [Module.finrank_prod] at hd
  rw [← (D.comp D).finrank_range_add_finrank_ker, two_mul, hd]

variable [CharP k 2] [IsAlgClosed k] [FiniteDimensional k V]

/-- Note 22 §1. Induct on the dimension using ker D and range D² for a shifted
first operator. This avoids Jordan blocks, including the nonsemisimple case. -/
theorem FlagPairs.dvd (h : FlagPairs E F) : 2^m ∣ finrank k V := by
  generalize hn : finrank k V = n
  induction n using Nat.strong_induction_on generalizing V m with
  | ind n ih =>
    rcases m with _ | m
    · simp
    by_cases hn0 : n = 0
    · simp [hn0]
    have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank k V)
    obtain ⟨c,hc⟩ := (E 0).exists_eigenvalue
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    let D : End k V := E 0 - c • LinearMap.id
    have shift (x : V) : D x = E 0 x - c • x := rfl
    have act (i : Fin (m+1)) (x : V) : D (E i x) = E i (D x) ∧
        D (F i x) = F i (D x) + if 0 = i then x else 0 := by
      obtain ⟨a,b⟩ := h 0 i (Fin.zero_le i) x
      simp only [shift, map_sub, map_smul, a, b]
      constructor
      · trivial
      · abel
    have first (x : V) : D (F 0 x) = F 0 (D x) + x := by simpa using (act 0 x).2
    have dim := dim_split_square D (F 0) first
    rw [hn] at dim
    have pos : 0 < finrank k (ker D) := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hv.2 ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp he) v
        (show D v = 0 by rw [shift, hv.apply_eq_smul, sub_self]))
    have tail : FlagPairs (fun i : Fin m => E i.succ) (fun j => F j.succ) := by
      intro i j hij x
      simpa only [Fin.succ_inj] using h i.succ j.succ (Nat.succ_le_succ hij) x
    have onK := tail.restrict (ker D) (by
      intro i x hx
      change D (E i.succ x) = 0
      rw [(act _ _).1, show D x = 0 from hx, map_zero]) (by
      intro i x hx
      change D (F i.succ x) = 0
      rw [(act _ _).2, show D x = 0 from hx, map_zero, ite_eq_right (Fin.succ_ne_zero i).symm, add_zero])
    have onR := h.restrict (range (D.comp D)) (by
      rintro i _ ⟨x,rfl⟩
      exact ⟨E i x, show D (D (E i x)) = E i (D (D x)) by rw [(act i x).1, (act i _).1]⟩) (by
      rintro i _ ⟨x,rfl⟩
      refine ⟨F i x, show D (D (F i x)) = F i (D (D x)) from ?_⟩
      rw [(act i x).2, map_add, (act i _).2]
      by_cases hi : 0 = i
      · simp only [ite_eq_left hi, add_assoc, ← two_smul k, show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2, zero_smul, add_zero]
      · simp [hi])
    have dk : 2^m ∣ finrank k (ker D) := ih _ (by omega) onK rfl
    have dr : 2^(m+1) ∣ finrank k (range (D.comp D)) := ih _ (by omega) onR rfl
    rw [dim]
    exact dvd_add dr (by rw [pow_succ']; exact mul_dvd_mul_left 2 dk)

/-- Equality in the bound forces irreducibility for the family of pairs. -/
theorem FlagPairs.irreducible (h : FlagPairs E F) (hd : finrank k V = 2^m)
    (U : Submodule k V) (he : ∀ i, ∀ x ∈ U, E i x ∈ U) (hf : ∀ i, ∀ x ∈ U, F i x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hu : finrank k U = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp hu)
  right
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm U.finrank_le (hd ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (h.restrict U he hf).dvd)

end LieCharTwo
