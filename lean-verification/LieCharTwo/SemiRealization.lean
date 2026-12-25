import LieCharTwo.SemiProfiles
import LieCharTwo.MatchingRanks

namespace LieCharTwo.SemiCounts

open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι]

noncomputable def bag {β : Type*} (f : α → β) := Finset.univ.val.map f

theorem bag_count {β : Type*} [DecidableEq β] (f : α → β) (i : β) :
    (bag f).count i = ∑ x, if f x = i then 1 else 0 := by
  rw [bag,Multiset.count_map,Finset.sum_boole]
  simp only [eq_comm (a := i),Nat.cast_id]
  rfl

theorem bag_get {β : Type*} (l : List β) : bag l.get = (l : Multiset β) := by
  rw [bag,Fin.univ_def]
  have h : (List.finRange l.length).map l.get = l := by ext; simp
  exact congrArg (fun t : List β => (t : Multiset β)) h

def ends (f : α → Cell) (z : α × Bool) := if z.2 then (f z.1).2 else (f z.1).1

theorem end_bag (f : α → Cell) : bag (ends f) = used (bag f) := by
  unfold used
  have t (g : Cell → ℕ) : (bag f).map g = bag (g ∘ f) := by
    simp [bag]
  rw [t,t]
  ext i
  rw [Multiset.count_add,bag_count,bag_count,bag_count,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_bool]
  simp [ends,add_comm]

theorem allocate (a : α → ℕ) (b : ι → ℕ) (h : bag a ≤ bag b) :
    ∃ u : α ↪ ι, ∀ x, b (u x) = a x := by
  have t (i : ℕ) : Fintype.card {x // a x = i} ≤ Fintype.card {y // b y = i} := by
    have g := Multiset.le_iff_count.mp h i
    rw [bag_count,bag_count,Finset.sum_boole,Finset.sum_boole] at g
    simpa only [Fintype.card_subtype,Nat.cast_id] using g
  let r (i : ℕ) := Classical.choice (Function.Embedding.nonempty_of_card_le (t i))
  let u (x : α) := r (a x) ⟨x,rfl⟩
  refine ⟨⟨fun x => (u x).val,?_⟩,fun x => (u x).property⟩
  intro x y he
  have e : a x = a y := (u x).property.symm.trans ((congrArg b he).trans (u y).property)
  have hx (i : ℕ) (d : a x = i) : (r i ⟨x,d⟩).val = (u x).val := by subst i; rfl
  have he' : (r (a y) ⟨x,e⟩).val = (r (a y) ⟨y,rfl⟩).val := by
    exact (hx _ e).trans he
  exact congrArg Subtype.val ((r (a y)).injective (Subtype.ext he'))

open Matchings

variable {k : Type*} [Field k]

def mate (z : α × Bool) : α × Bool := (z.1,!z.2)

omit [Fintype α] in
theorem mate_mate (z : α × Bool) : mate (mate z) = z := by simp [mate]

noncomputable def matching (k : Type*) [Field k] (u : α × Bool ↪ ι) : Matrix ι ι k :=
  Matrix.of fun x y => if ∃ z, u z = x ∧ u (mate z) = y then 1 else 0

omit [Fintype ι] in
theorem matching_ne (u : α × Bool ↪ ι) (x y : ι) :
    matching k u x y ≠ 0 ↔ ∃ z, u z = x ∧ u (mate z) = y := by
  simp only [matching,Matrix.of_apply]
  split <;> simp_all

omit [Fintype ι] in
theorem matching_sym (u : α × Bool ↪ ι) (x y : ι) : matching k u x y = matching k u y x := by
  have t (a b : ι) (h : ∃ z, u z = a ∧ u (mate z) = b) : ∃ z, u z = b ∧ u (mate z) = a := by
    obtain ⟨z,rfl,rfl⟩ := h
    exact ⟨mate z,rfl,by rw [mate_mate]⟩
  simp only [matching,Matrix.of_apply]
  exact if_congr (Iff.intro (t x y) (t y x)) rfl rfl

omit [Fintype ι] in
theorem matching_alt (u : α × Bool ↪ ι) (x : ι) : matching k u x x = 0 := by
  by_contra h
  obtain ⟨z,r,s⟩ := (matching_ne ..).mp h
  have t := congrArg Prod.snd (u.injective (r.trans s.symm))
  simp [mate] at t

omit [Fintype ι] in
theorem matching_partial (u : α × Bool ↪ ι) : Partial (matching k u) := by
  intro x y h
  obtain ⟨z,rfl,rfl⟩ := (matching_ne ..).mp h
  refine ⟨ite_eq_left (show ∃ a, u a = u z ∧ u (mate a) = u (mate z) from ⟨z,rfl,rfl⟩),?_,?_⟩
  · intro w hw
    obtain ⟨v,e,rfl⟩ := (matching_ne ..).mp hw
    rw [u.injective e]
  · intro w hw
    obtain ⟨v,rfl,e⟩ := (matching_ne ..).mp hw
    have g := congrArg mate (u.injective e)
    rw [mate_mate,mate_mate] at g
    rw [g]

theorem sum_matching (k : Type*) [Field k] [DecidableEq k] (u : α × Bool ↪ ι) (w : ι → ι → ℕ) :
    (∑ e : ι × ι, if matching k u e.1 e.2 ≠ 0 then w e.1 e.2 else 0) =
    ∑ z, w (u z) (u (mate z)) := by
  symm
  apply Fintype.sum_of_injective (fun z => (u z,u (mate z)))
  · intro z t e
    exact u.injective (congrArg Prod.fst e)
  · rintro ⟨x,y⟩ h
    apply ite_eq_right
    intro ne
    obtain ⟨z,r,s⟩ := (matching_ne ..).mp ne
    exact h ⟨z,Prod.ext r s⟩
  · intro z
    exact (ite_eq_left ((matching_ne ..).mpr ⟨z,rfl,rfl⟩)).symm

theorem matching_rank (k : Type*) [Field k] [DecidableEq k] [DecidableEq ι] (u : α × Bool ↪ ι) :
    (matching k u).rank = 2 * Fintype.card α := by
  rw [rank_hits (matching_partial _),hits,sum_matching k u (fun _ _ => 1)]
  simp [mul_comm]

theorem matching_entries (k : Type*) [Field k] [DecidableEq k] (b : ι → ℕ) (f : α → Cell)
    (u : α × Bool ↪ ι) (h : ∀ z, b (u z) = ends f z) (i j : ℕ) :
    entries b (matching k u) i j = (bag f).count (i,j) + (bag f).count (j,i) := by
  let w (x y : ι) := if b x = i ∧ b y = j then 1 else 0
  trans ∑ z, w (u z) (u (mate z))
  · rw [← sum_matching k u w,entries]
    apply Finset.sum_congr rfl; intro x _
    unfold w
    split_ifs <;> tauto
  rw [Fintype.sum_prod_type,bag_count,bag_count,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_bool]
  simp only [w,h,ends,mate,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
  obtain ⟨x,y⟩ := f a
  simp [add_comm,and_comm]

theorem below_diag {n : ℕ} {l : List ℕ} {p : Profile}
    (hp : Fits n (slots l) (cells l.length) p) {i j : ℕ} (h : i < j) : p.count (j,i) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro e
  exact h.not_ge ((cell_iff _ _ _).mp (hp.2.2 _ e)).1

/-- Note 200 §2. Every admissible block profile occurs, with the specified rank. -/
theorem realize (k : Type*) [Field k] [DecidableEq k] [LinearOrder ι]
    (b : ι → ℕ) {l : List ℕ} (hb : bag b = (slots l : Multiset ℕ))
    {n : ℕ} {p : Profile} (hp : Fits n (slots l) (cells l.length) p) :
    ∃ M : Matrix ι ι k, Partial M ∧ (∀ x y, M x y = M y x) ∧ (∀ x, M x x = 0) ∧
      M.rank = 2*n ∧ ∀ i j, i ≤ j → pairs b M i j = p.count (i,j) := by
  let f := p.toList.get
  have hf : bag f = p := (bag_get _).trans (Multiset.coe_toList _)
  have t : bag (ends f) ≤ bag b := by rw [end_bag,hf,hb]; exact hp.2.1
  obtain ⟨u,hu⟩ := allocate _ _ t
  refine ⟨matching k u,matching_partial _,matching_sym _,matching_alt _,?_,?_⟩
  · rw [matching_rank,Fintype.card_fin,Multiset.length_toList,hp.1]
  intro i j h
  have e := matching_entries k b f u hu i j
  rw [hf] at e
  rcases h.eq_or_lt with rfl|a
  · rw [diagonal_pairs (matching_sym _) (matching_alt _)] at e
    omega
  rw [pairs,ite_eq_right a.ne,e,below_diag hp a,add_zero]

theorem canonical_realization (k : Type*) [Field k] [DecidableEq k]
    {l : List ℕ} {n : ℕ} (p : Admissible n l) :
    ∃ M : Matrix (Fin (slots l).length) (Fin (slots l).length) k,
      Partial M ∧ (∀ x y, M x y = M y x) ∧ (∀ x, M x x = 0) ∧ M.rank = 2*n ∧
      ∀ i j, i ≤ j → pairs (slots l).get M i j = p.val.count (i,j) :=
  realize k _ (bag_get _) p.property

theorem counts_injective {l : List ℕ} {n : ℕ} (p q : Admissible n l)
    (h : ∀ i j, i ≤ j → p.val.count (i,j) = q.val.count (i,j)) : p = q := by
  apply Subtype.ext
  ext ⟨i,j⟩
  rcases le_or_gt i j with a|a
  · exact h _ _ a
  rw [below_diag p.property a,below_diag q.property a]

end LieCharTwo.SemiCounts
