import LieCharTwo.Support
import LieCharTwo.Arithmetic

namespace LieCharTwo.Frame

open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
variable (T : Frame k L n)

/-- A nonzero toral operator cannot vanish on all weight spaces. -/
theorem detect (D : LieDerivation k L L) (h : ∀ a, ∀ x ∈ T.X a, D x = 0) : D = 0 := by
  ext x
  have hx : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun y => D y = 0) hx h (map_zero D) ?_
  intro u v hu hv
  rw [map_add, hu, hv, add_zero]

variable [LieAlgebra.IsSimple k L]

/-- If every possible target of the action on the odd part is missing, the source vanishes. -/
theorem missing (i : Fin n) (b : Index n)
    (h : ∀ c : Index n, c i = 1 → T.X c = ⊥ ∨ T.X (b+c) = ⊥) : T.X b = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply T.outside_faithful i
  intro w hw
  refine Submodule.iSup_induction (fun c : Index n => ⨆ (_ : c i = 1), T.X c)
    (motive := fun z => ⁅x, z⁆ = 0) hw ?_ (lie_zero x) ?_
  · intro c y hy
    refine Submodule.iSup_induction (fun _ : c i = 1 => T.X c)
      (motive := fun z => ⁅x, z⁆ = 0) hy ?_ (lie_zero x) ?_
    · intro hc z hz
      rcases h c hc with he | he
      · rw [(Submodule.eq_bot_iff _).mp he z hz, lie_zero]
      · exact (Submodule.eq_bot_iff _).mp he _ (T.bracket_mem hx hz)
    · intro u v hu hv; rw [lie_add, hu, hv, add_zero]
  · intro u v hu hv; rw [lie_add, hu, hv, add_zero]

/-- All three weights occur already for any two-element frame. No maximality needed. -/
theorem rank_two_support (S : Frame k L 2) (a : Index 2) (ha : a ≠ 0) : S.X a ≠ ⊥ := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, a i = 1 := by
    have aux : ∀ b : Index 2, b ≠ 0 → ∃ j, b j = 1 := by decide
    exact aux a ha
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, i ≠ j := by fin_cases i <;> decide
  have kill (b : Index 2) (hb : b ≠ 0) (hbi : b i = 0) : S.X b = ⊥ := by
    apply S.missing i
    intro c hc
    have pair : ∀ (p q : Fin 2), p ≠ q → ∀ t, t = p ∨ t = q := by decide
    have ext2 (u v : Index 2) (e : u i = v i) (f : u j = v j) : u = v := by
      funext t
      rcases pair i j hj t with rfl | rfl <;> assumption
    by_cases e : c j = a j
    · left; rwa [ext2 c a (hc.trans hi.symm) e]
    · have hbj : b j ≠ 0 := fun g => hb (ext2 b 0 hbi g)
      have add : ∀ r s t : ZMod 2, r ≠ 0 → s ≠ t → r + s = t := by decide
      right
      rwa [ext2 (b+c) a (by simp [hbi, hc, hi]) (add _ _ _ hbj e)]
  have evalRow (c : Index 2) (x : L) (hx : x ∈ S.X c) :
      S.op j x = scalar k (1 + a j) • S.op i x := by
    by_cases hc : c = a
    · subst c; rw [(Submodule.eq_bot_iff _).mp h x hx]; simp
    by_cases hb : c ≠ 0 ∧ c i = 0
    · rw [(Submodule.eq_bot_iff _).mp (kill c hb.1 hb.2) x hx]; simp
    have aux : ∀ (u v : Index 2) (p q : Fin 2), u p = 1 → p ≠ q → v ≠ u →
        ¬(v ≠ 0 ∧ v p = 0) → v q = (1 + u q) * v p := by decide
    have e : S.op j x = scalar k (c j) • x := hx j
    have f : S.op i x = scalar k (c i) • x := hx i
    rw [e, f, aux a c i j hi hj hc hb, map_mul, mul_smul]
  have hd : S.op j - scalar k (1 + a j) • S.op i = 0 := by
    apply S.detect
    intro c x hx
    rw [LieDerivation.sub_apply, LieDerivation.smul_apply, evalRow c x hx, sub_self]
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit (1 + a j) with he | he
  · apply S.independent.ne_zero j
    simpa [he] using sub_eq_zero.mp hd
  · apply hj
    apply S.independent.injective
    simpa [he] using (sub_eq_zero.mp hd).symm


/-- The remaining inputs of Note 22 are uniformity and the flag divisibility alternative. -/
theorem rank_two_bound_of_flag [FiniteDimensional k L] (S : Frame k L 2) (u : S.Uniform)
    (flag : ∀ d, S.Full d → d = 1 ∨ (Even d ∧ 2^(d/2) ∣ 2*d)) :
    ∃ d ∈ ({1, 2, 4, 8} : Finset ℕ), S.Full d := by
  have one : (1 : Index 2) ≠ 0 := one_ne_zero
  have hp : S.mult 1 ≠ 0 := fun h => S.rank_two_support 1 one (Submodule.finrank_eq_zero.mp h)
  have hf : S.Full (S.mult 1) := ⟨Nat.pos_of_ne_zero hp, fun a ha =>
    u a 1 ha one (S.rank_two_support a ha) (S.rank_two_support 1 one)⟩
  refine ⟨_, ?_, hf⟩
  rcases flag _ hf with h | ⟨he, hd⟩
  · simp [h]
  · rcases flag_arithmetic hf.1 he hd with h | h | h <;> simp [h]

end LieCharTwo.Frame
