import LieCharTwo.MarkedCount

namespace LieCharTwo.PairCount

variable {α : Type*}

/-- Multisets of r groups drawn with repetition from a finite alphabet. -/
def pick : ℕ → List α → List (Multiset α)
  | 0, _ => [0]
  | _+1, [] => []
  | r+1, x::xs => pick (r+1) xs ++ (pick r (x::xs)).map (x ::ₘ ·)

theorem mem_pick (s : Multiset α) (r : ℕ) (xs : List α) :
    s ∈ pick r xs ↔ s.card = r ∧ ∀ x ∈ s, x ∈ xs := by
  classical
  induction r generalizing s xs with
  | zero =>
    rw [pick, List.mem_singleton, Multiset.card_eq_zero]
    exact ⟨fun h => ⟨h, by simp [h]⟩, And.left⟩
  | succ r ih =>
    induction xs with
    | nil =>
      rw [pick]
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hc h
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
      exact h x hx
    | cons x xs il =>
      rw [pick, List.mem_append, List.mem_map, il]
      constructor
      · rintro (⟨hc, hm⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨hc, fun y hy => List.mem_cons_of_mem _ (hm y hy)⟩
        · obtain ⟨hc, hm⟩ := (ih _ _).mp ht
          refine ⟨by rw [Multiset.card_cons, hc], fun y hy => ?_⟩
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · exact List.mem_cons_self
          · exact hm _ hy
      · rintro ⟨hc, hm⟩
        by_cases hx : x ∈ s
        · right
          obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
          rw [Multiset.card_cons] at hc
          exact ⟨t, (ih _ _).mpr ⟨by omega, fun y hy => hm y (Multiset.mem_cons_of_mem hy)⟩, rfl⟩
        · exact Or.inl ⟨hc, fun y hy => (List.mem_cons.mp (hm y hy)).resolve_left
            (fun he => hx (he ▸ hy))⟩

theorem nodup_pick (r : ℕ) {xs : List α} (h : xs.Nodup) : (pick r xs).Nodup := by
  induction r generalizing xs with
  | zero => simp [pick]
  | succ r ih =>
    induction xs with
    | nil => simp [pick]
    | cons x xs il =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
      rw [pick, List.nodup_append]
      refine ⟨il ht, (ih h).map (fun _ _ he => (Multiset.cons_inj_right x).mp he), ?_⟩
      intro s hs t hmem he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
      exact hx ((mem_pick s _ _).mp hs |>.2 x (by rw [he]; simp))

variable {R : Type*} [CommRing R] (w : α → ℕ) (x : R)

def mass (s : Multiset α) := (s.map w).sum

def H (r : ℕ) (xs : List α) := ((pick r xs).map fun s => x ^ mass w s).sum

def G (xs : List α) := (xs.map fun y => x ^ w y).sum

theorem h_step (r : ℕ) (y : α) (xs : List α) :
    H w x (r+1) (y::xs) = H w x (r+1) xs + x ^ w y * H w x r (y::xs) := by
  simp only [H, pick, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    mass, Multiset.map_cons, Multiset.sum_cons, pow_add, List.sum_map_mul_left]

theorem one (xs : List α) : H w x 1 xs = G w x xs := by
  induction xs with
  | nil => simp [H, G, pick]
  | cons y ys ih =>
    rw [h_step, ih]
    simp [H, G, pick, mass, add_comm]

theorem two (xs : List α) : 2 * H w x 2 xs = (G w x xs)^2 + G w (x^2) xs := by
  induction xs with
  | nil => simp [H, G, pick]
  | cons y ys ih =>
    rw [h_step, one]
    simp only [G, List.map_cons, List.sum_cons, pow_right_comm x 2 (w y)] at ih ⊢
    linear_combination ih

theorem three (xs : List α) : 6 * H w x 3 xs =
    (G w x xs)^3 + 3 * G w x xs * G w (x^2) xs + 2 * G w (x^3) xs := by
  induction xs with
  | nil => simp [H, G, pick]
  | cons y ys ih =>
    rw [h_step]
    have t := two w x (y::ys)
    simp only [G, List.map_cons, List.sum_cons, pow_right_comm x 2 (w y),
      pow_right_comm x 3 (w y)] at t ih ⊢
    linear_combination ih + 3 * x ^ w y * t

abbrev Part := ℕ × ℕ

def size (p : Part) := p.1 + p.2

def layer (j : ℕ) : List Part := (List.range (j/2 + 1)).map fun a => (a, j-a)

def alphabet : ℕ → List Part
  | 0 => []
  | n+1 => layer (n+1) ++ alphabet n

theorem layer_mem (a b j : ℕ) : (a,b) ∈ layer j ↔ a ≤ b ∧ a+b = j := by
  simp [layer]
  omega

theorem alphabet_mem (a b h : ℕ) :
    (a,b) ∈ alphabet h ↔ a ≤ b ∧ 0 < b ∧ a+b ≤ h := by
  induction h with
  | zero => simp [alphabet]; omega
  | succ h ih => rw [alphabet, List.mem_append, layer_mem, ih]; omega

theorem alphabet_nodup (h : ℕ) : (alphabet h).Nodup := by
  induction h with
  | zero => simp [alphabet]
  | succ h ih =>
    rw [alphabet, List.nodup_append]
    refine ⟨List.nodup_range.map (fun _ _ he => congrArg Prod.fst he), ih, ?_⟩
    rintro ⟨a,b⟩ hab _ hcd rfl
    rw [layer_mem] at hab
    rw [alphabet_mem] at hcd
    omega

theorem series_step (h : ℕ) : G size x (alphabet (h+1)) =
    (↑((h+1)/2+1 : ℕ) : R) * x^(h+1) + G size x (alphabet h) := by
  rw [alphabet, G, List.map_append, List.sum_append]
  congr 1
  have t : ((layer (h+1)).map fun y => x ^ size y) =
      (layer (h+1)).map (fun _ => x^(h+1)) := by
    apply List.map_congr_left
    rintro ⟨a,b⟩ hab
    rw [size, (layer_mem a b _).mp hab |>.2]
  rw [t, List.map_const', List.sum_replicate, nsmul_eq_mul]
  simp [layer]

open Polynomial

noncomputable def poly (r : ℕ) (xs : List α) := H w (X : ℚ[X]) r xs

def number (r h : ℕ) (xs : List α) :=
  ((pick r xs).filter fun s => decide (mass w s = h)).length

theorem coeff (r h : ℕ) (xs : List α) :
    (poly w r xs).coeff h = (number w r h xs : ℚ) := by
  unfold poly H number
  induction pick r xs with
  | nil => simp
  | cons s ss ih =>
    by_cases he : mass w s = h
    · simp [he, ih, coeff_X_pow, add_comm]
    · simp [he, Ne.symm he, ih, coeff_X_pow]

def valid (r h : ℕ) (s : Multiset Part) : Prop :=
  s.card = r ∧ mass size s = h ∧ ∀ p ∈ s, p.1 ≤ p.2 ∧ 0 < p.2

abbrev Groups (r h : ℕ) := ↥{s : Multiset Part | valid r h s}

def casesOf (r h : ℕ) := (pick r (alphabet h)).filter fun s => decide (mass size s = h)

theorem exact_list (r h : ℕ) (s : Multiset Part) : s ∈ casesOf r h ↔ valid r h s := by
  simp only [casesOf, List.mem_filter, mem_pick, decide_eq_true_eq, valid]
  constructor
  · rintro ⟨⟨hc, hm⟩, hw⟩
    refine ⟨hc, hw, ?_⟩
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,_⟩ := (alphabet_mem a b h).mp (hm _ hab)
    exact ⟨ha,hb⟩
  · rintro ⟨hc, hw, hm⟩
    refine ⟨⟨hc, ?_⟩, hw⟩
    rintro ⟨a,b⟩ hab
    have g := hm _ hab
    apply (alphabet_mem a b h).mpr
    refine ⟨g.1, g.2, ?_⟩
    rw [← hw]
    exact Multiset.le_sum_of_mem (m := s.map size) (a := a+b) (Multiset.mem_map.mpr ⟨(a,b), hab, rfl⟩)

noncomputable instance groupsFintype (r h : ℕ) : Fintype (Groups r h) :=
  Fintype.ofFinset (p := {s | valid r h s}) (casesOf r h).toFinset (fun s => List.mem_toFinset.trans (exact_list r h s))

theorem cardinal (r h : ℕ) : Nat.card (Groups r h) = number size r h (alphabet h) := by
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_ofFinset (casesOf r h).toFinset
    (fun s => List.mem_toFinset.trans (exact_list r h s))]
  exact List.toFinset_card_of_nodup ((nodup_pick r (alphabet_nodup h)).filter _)

abbrev Label (h : ℕ) := Groups 1 h ⊕ Groups 2 h ⊕ Groups 3 h

noncomputable def P (h : ℕ) (u : ℚ[X]) := G size u (alphabet h)

theorem formula (h : ℕ) :
    (6 : ℚ) * Nat.card (Label h) = (6 * P h X + 3 * ((P h X)^2 + P h (X^2)) +
      ((P h X)^3 + 3 * P h X * P h (X^2) + 2 * P h (X^3))).coeff h := by
  have t : 6 * P h X + 3 * ((P h X)^2 + P h (X^2)) +
      ((P h X)^3 + 3 * P h X * P h (X^2) + 2 * P h (X^3)) =
      C (6 : ℚ) * (poly size 1 (alphabet h) + (poly size 2 (alphabet h) + poly size 3 (alphabet h))) := by
    unfold P poly
    rw [← three, ← two, one]
    rw [show C (6 : ℚ) = (6 : ℚ[X]) from map_ofNat C 6]
    ring
  rw [t, coeff_C_mul, coeff_add, coeff_add, coeff, coeff, coeff]
  simp only [Label, Nat.card_sum, cardinal, Nat.cast_add]

noncomputable def fast : ℕ → ℕ → List Part → ℕ
  | 0 => fun h _ => if h = 0 then 1 else 0
  | r+1 => fun h ps => (List.rec (motive := fun _ : List Part => ℕ) 0
        (fun p qs t => t + if size p ≤ h then fast r (h - size p) (p::qs) else 0) ps)

theorem fast_eq (r h : ℕ) (ps : List Part) : number size r h ps = fast r h ps := by
  induction r generalizing h ps with
  | zero =>
    by_cases hz : h = 0
    · simp [fast, number, pick, mass, hz]
    · simp [fast, number, pick, mass, hz, Ne.symm hz]
  | succ r ih =>
    induction ps with
    | nil => simp [fast, number, pick]
    | cons p ps il =>
      change _ = fast (r+1) h ps + (if size p ≤ h then fast r (h - size p) (p::ps) else 0)
      rw [← il]
      by_cases hp : size p ≤ h
      · rw [ite_eq_left hp, ← ih]
        simp only [number, pick, List.filter_append, List.length_append, List.filter_map,
          List.length_map, Function.comp_def, mass, Multiset.map_cons, Multiset.sum_cons]
        congr 3
        funext s
        apply decide_eq_decide.mpr
        omega
      · rw [ite_eq_right hp, add_zero]
        have q (s : Multiset Part) : size p + (s.map size).sum ≠ h := by omega
        simp [number, pick, List.filter_map, Function.comp_def, mass, q]

noncomputable def total (h : ℕ) := fast 1 h (alphabet h) + (fast 2 h (alphabet h) + fast 3 h (alphabet h))

theorem total_eq (h : ℕ) : Nat.card (Label h) = total h := by
  simp only [Label, Nat.card_sum, cardinal, fast_eq, total]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem table : [2,3,4,5,6,7,8,9,10].map (fun h => Nat.card (Label h)) =
    [3,5,10,15,27,38,60,84,122] := by
  simp only [List.map_cons, List.map_nil, total_eq]
  decide +kernel

/-- Combined row of note 251. Each summand still needs a classification theorem. -/
abbrev Both (h : ℕ) := MarkedCount.Label h ⊕ Label h

theorem both (h : ℕ) : Nat.card (Both h) = (MarkedCount.numerator h + 9) / 18 + total h := by
  rw [Both, Nat.card_sum, MarkedCount.rounded, total_eq]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem both_table : [2,3,4,5,6,7,8,9,10].map (fun h => Nat.card (Both h)) =
    [6,11,22,36,60,88,132,183,255] := by
  simp only [List.map_cons, List.map_nil, both]
  decide +kernel

end LieCharTwo.PairCount
