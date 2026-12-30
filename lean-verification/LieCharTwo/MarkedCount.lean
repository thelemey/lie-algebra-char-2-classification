import Mathlib

namespace LieCharTwo.MarkedCount

open Multiset

/-- Parts are stored as length minus one. The mark is a value, not a position. -/
abbrev Marked (t h : ℕ) := {p : ℕ × Multiset ℕ //
  p.1 ∈ p.2 ∧ p.2.card = t + 1 ∧ p.2.sum + (t + 1) = h}

abbrev Small (t n : ℕ) := {s : Multiset ℕ // s.card = t ∧ s.sum < n}

def removeMark (t h : ℕ) : Marked t h ≃ Small t (h - t) where
  toFun p := ⟨p.val.2.erase p.val.1, by
    obtain ⟨ha, hb, hc⟩ := p.property
    have g := cons_erase ha
    exact ⟨by have := congrArg Multiset.card g; rw [card_cons] at this; omega,
      by have := congrArg Multiset.sum g; rw [sum_cons] at this; omega⟩⟩
  invFun s := ⟨(h - t - 1 - s.val.sum, (h - t - 1 - s.val.sum) ::ₘ s.val), by
    obtain ⟨hc, hs⟩ := s.property
    refine ⟨mem_cons_self _ _, by rw [card_cons, hc], ?_⟩
    rw [sum_cons]
    omega⟩
  left_inv p := by
    obtain ⟨ha, hb, hc⟩ := p.property
    have g := cons_erase ha
    have hs := congrArg Multiset.sum g
    rw [sum_cons] at hs
    apply Subtype.ext
    dsimp
    rw [show h - t - 1 - (p.val.2.erase p.val.1).sum = p.val.1 by omega, g]
  right_inv s := Subtype.ext (erase_cons_head _ _)

theorem sum_succ (s : Multiset ℕ) : (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [map_cons, sum_cons, ih, sum_cons, card_cons]; omega

def insert (t n : ℕ) : Small t n ⊕ Small (t+1) (n-(t+1)) → Small (t+1) n
  | .inl s => ⟨0 ::ₘ s.val, by simp [s.property.1, s.property.2]⟩
  | .inr s => ⟨s.val.map Nat.succ, by
      rw [card_map, sum_succ, s.property.1]
      have := s.property.2
      omega⟩

theorem disjoint (s t : Multiset ℕ) : 0 ::ₘ s ≠ t.map Nat.succ := by
  intro h
  have g : 0 ∈ t.map Nat.succ := h ▸ mem_cons_self 0 s
  simp at g

theorem insert_bijective (t n : ℕ) : Function.Bijective (insert t n) := by
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext ((cons_inj_right 0).mp (congrArg Subtype.val h)))
    · exact (disjoint _ _ (congrArg Subtype.val h)).elim
    · exact (disjoint _ _ (congrArg Subtype.val h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (map_injective Nat.succ_injective (congrArg Subtype.val h)))
  · rintro ⟨s, hc, hs⟩
    by_cases hz : 0 ∈ s
    · obtain ⟨v, rfl⟩ := exists_cons_of_mem hz
      rw [card_cons] at hc
      rw [sum_cons, zero_add] at hs
      exact ⟨.inl ⟨v, Nat.succ.inj hc, hs⟩, rfl⟩
    · have he : (s.map Nat.pred).map Nat.succ = s := by
        rw [map_map]
        exact (map_congr (f := Nat.succ ∘ Nat.pred) (g := id) rfl fun x hx =>
          Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero fun eq => hz (eq ▸ hx))).trans (map_id _)
      have hh := sum_succ (s.map Nat.pred)
      rw [he, card_map, hc] at hh
      exact ⟨.inr ⟨s.map Nat.pred, by rw [card_map, hc], by omega⟩, Subtype.ext he⟩

instance finiteSmall (t n : ℕ) : Finite (Small t n) := by
  induction h : t + n using Nat.strong_induction_on generalizing t n with
  | ind d ih =>
    cases n with
    | zero =>
      have : IsEmpty (Small t 0) := ⟨fun s => (Nat.not_lt_zero _) s.property.2⟩
      infer_instance
    | succ n =>
      cases t with
      | zero =>
        have : Subsingleton (Small 0 (n+1)) := ⟨fun x y => Subtype.ext
          ((card_eq_zero.mp x.property.1).trans (card_eq_zero.mp y.property.1).symm)⟩
        infer_instance
      | succ t =>
        have : Finite (Small t (n+1)) := ih _ (by omega) t (n+1) rfl
        have : Finite (Small (t+1) (n+1-(t+1))) := ih _ (by omega) (t+1) (n+1-(t+1)) rfl
        exact Finite.of_equiv _ (Equiv.ofBijective _ (insert_bijective t (n+1)))

instance finiteMarked (t h : ℕ) : Finite (Marked t h) :=
  Finite.of_equiv _ (removeMark t h).symm

noncomputable def p (t h : ℕ) := Nat.card (Marked t h)

theorem card_small (t h : ℕ) : p t h = Nat.card (Small t (h-t)) :=
  Nat.card_congr (removeMark t h)

theorem short {t h : ℕ} (ht : h ≤ t) : p t h = 0 := by
  rw [card_small, Nat.sub_eq_zero_of_le ht]
  have : IsEmpty (Small t 0) := ⟨fun s => (Nat.not_lt_zero _) s.property.2⟩
  simp

theorem single (h : ℕ) : p 0 (h+1) = 1 := by
  rw [card_small, Nat.sub_zero]
  let _ : Unique (Small 0 (h+1)) :=
    ⟨⟨⟨0, by simp⟩⟩, fun s => Subtype.ext (card_eq_zero.mp s.property.1)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem step (t h : ℕ) : p (t+1) (h+1) = p t h + p (t+1) (h-t) := by
  rw [card_small, card_small, card_small, Nat.add_sub_add_right,
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.ofBijective _ (insert_bijective t (h-t))).symm

/-- The extra bit occurs only in the summand with four parts. -/
abbrev Block (h : ℕ) := Marked 0 h ⊕ Marked 1 h ⊕ Marked 2 h ⊕ (Marked 3 h × Fin 2)

abbrev Label (h : ℕ) := Block h ⊕ Block (h-1)

noncomputable def count (h : ℕ) := Nat.card (Label h)

theorem block_card (h : ℕ) :
    Nat.card (Block h) = p 0 h + (p 1 h + (p 2 h + p 3 h * 2)) := by
  simp only [Block, p, Nat.card_sum, Nat.card_prod, Nat.card_fin]

theorem count_eq (h : ℕ) : count h = Nat.card (Block h) + Nat.card (Block (h-1)) :=
  Nat.card_sum

theorem two (h : ℕ) : p 1 (h+1) = h := by
  induction h with
  | zero => exact short (by decide)
  | succ h ih => rw [step 0, single, Nat.sub_zero, ih, add_comm]

theorem three_step (h : ℕ) : p 2 (h+2) = h + p 2 h := by
  rw [step 1 (h+1), two, Nat.add_sub_cancel]

theorem three_pair (h : ℕ) : 2 * (p 2 (h+1) + p 2 h) + h = h ^ 2 := by
  induction h with
  | zero => rw [short (t := 2) (h := 1) (by decide), short (by decide)]; decide
  | succ h ih =>
    rw [three_step]
    nlinarith

theorem four_step (h : ℕ) : p 3 (h+3) = p 2 (h+2) + p 3 h := by
  rw [step 2 (h+2), Nat.add_sub_cancel]

theorem block (h : ℕ) : Nat.card (Block h) = h + p 2 h + 2 * p 3 h := by
  rw [block_card]
  have t := step 0 h
  rw [two, Nat.sub_zero] at t
  change h = p 0 h + p 1 h at t
  omega

theorem small_block (h : ℕ) (hh : h ≤ 2) : Nat.card (Block h) = h := by
  rw [block, short hh, short (show h ≤ 3 by omega)]
  omega

theorem initial (h : ℕ) (hh : h ≤ 2) : count h = h + (h-1) := by
  rw [count_eq, small_block h hh, small_block (h-1) (by omega)]

theorem jump (h : ℕ) : count (h+3) = count h + h^2 + 4*h + 6 := by
  cases h with
  | zero =>
    rw [initial 0 (by decide), count_eq, small_block 2 (by decide), block, three_step 1,
      short (by decide : 1 ≤ 2), short (by decide : 3 ≤ 3)]
    decide
  | succ h =>
    rw [count_eq, count_eq, show h.succ + 3 - 1 = h+3 by omega, Nat.succ_sub_one]
    simp only [block]
    have hp := three_pair h
    have g := four_step h
    have v := four_step (h+1)
    have d := three_step (h+2)
    have e := three_step (h+1)
    have f := three_step h
    rw [show h.succ^2 = h^2 + 2*h + 1 by rw [Nat.succ_eq_add_one]; ring]
    simp only [Nat.add_assoc, Nat.reduceAdd] at g v d e f ⊢
    omega

def numerator (h : ℕ) := (2*h+1) * (h^2+h+4)

theorem error_bound (h : ℕ) :
    18 * count h ≤ numerator h + 4 ∧ numerator h ≤ 18 * count h + 4 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hh : h ≤ 2
    · rw [initial h hh]
      interval_cases h <;> decide
    · obtain ⟨j, rfl⟩ : ∃ j, h = j+3 := ⟨h-3, by omega⟩
      have g := ih j (by omega)
      rw [jump, show numerator (j+3) = numerator j + 18*(j^2+4*j+6) by unfold numerator; ring]
      omega

theorem rounded (h : ℕ) : Nat.card (Label h) = (numerator h + 9) / 18 := by
  change count h = _
  have := error_bound h
  omega

theorem unique_nearest (h r : ℕ) :
    (18*r ≤ numerator h + 9 ∧ numerator h ≤ 18*r + 9) ↔ r = count h := by
  have := error_bound h
  omega

theorem table : [2,3,4,5,6,7,8,9,10].map count = [3,6,12,21,33,50,72,99,133] := by
  simp only [List.map_cons, List.map_nil, count, rounded]
  decide

/-- The remaining input for the class count is a complete, surjective label. -/
theorem classes {A : Type*} (h : ℕ) (s : Setoid A) (f : A → Label h)
    (complete : ∀ x y, s.r x y ↔ f x = f y) (onto : Function.Surjective f) :
    Nat.card (Quotient s) = (numerator h + 9) / 18 := by
  let g : Quotient s → Label h := Quotient.lift f fun x y hxy => (complete x y).mp hxy
  have bij : Function.Bijective g := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y => exact fun he => Quotient.sound ((complete x y).mpr he)
    · intro l
      obtain ⟨x, rfl⟩ := onto l
      exact ⟨Quotient.mk s x, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective g bij)).trans (rounded h)

end LieCharTwo.MarkedCount
