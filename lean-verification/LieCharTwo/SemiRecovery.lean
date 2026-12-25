import LieCharTwo.SemiRealization
import LieCharTwo.MatchingOrbits

namespace LieCharTwo.SemiCounts

open Matchings
open scoped Classical

variable {α ι k : Type*} [Fintype α] [Fintype ι] [LinearOrder ι] [Field k] [DecidableEq k]
  {M : Matrix ι ι k}

omit [LinearOrder ι] in
theorem bag_le (u : α ↪ ι) (b : ι → ℕ) : bag (b ∘ u) ≤ bag b := by
  apply Multiset.le_iff_count.mpr
  intro i
  rw [bag_count,bag_count,Finset.sum_boole,Finset.sum_boole]
  simpa only [Fintype.card_subtype,Nat.cast_id,Function.comp_apply] using
    Fintype.card_le_of_injective (fun x : {x // b (u x) = i} =>
      (⟨u x.val,x.property⟩ : {y // b y = i})) (fun _ _ h => Subtype.ext (u.injective (congrArg Subtype.val h)))

noncomputable def extract (b : ι → ℕ) (M : Matrix ι ι k) := bag (color b M)

theorem extract_count (b : ι → ℕ) (M : Matrix ι ι k) (i j : ℕ) (h : i ≤ j) :
    (extract b M).count (i,j) = pairs b M i j := by
  have t := fiber b M i j
  rw [ite_eq_left h,Fintype.card_subtype] at t
  rw [extract,bag_count,Finset.sum_boole,Nat.cast_id,t]

omit [Fintype ι] [DecidableEq k] in
def place (b : ι → ℕ) (a : Partial M) (s : ∀ x y, M x y = M y x) : Edge b M × Bool ↪ ι :=
  ⟨fun z => tip (mate z), (distinct (b := b) a s).comp (Function.LeftInverse.injective mate_mate)⟩

theorem reconstruct (b : ι → ℕ) (a : Partial M) (s : ∀ x y, M x y = M y x) (t : ∀ x, M x x = 0) :
    matching k (place b a s) = M := by
  ext x y
  have h : matching k (place b a s) x y ≠ 0 ↔ M x y ≠ 0 := by
    rw [matching_ne,adjacency (b := b) s t]
    constructor
    · rintro ⟨⟨e,_|_⟩,r,q⟩
      · exact ⟨e,Or.inl ⟨r,q⟩⟩
      · exact ⟨e,Or.inr ⟨q,r⟩⟩
    · rintro ⟨e,⟨p,q⟩|⟨p,q⟩⟩
      · exact ⟨(e,false),p,q⟩
      · exact ⟨(e,true),q,p⟩
  by_cases r : M x y = 0
  · simpa [r] using h
  exact ((matching_partial _ x y (h.mpr r)).1).trans (a x y r).1.symm

theorem extract_rank (b : ι → ℕ) (a : Partial M) (s : ∀ x y, M x y = M y x) (t : ∀ x, M x x = 0) :
    M.rank = 2 * (extract b M).card := by
  have h := matching_rank k (place b a s)
  rw [reconstruct _ _ _ t] at h
  simpa [extract,bag] using h

theorem extract_fits (b : ι → ℕ) {l : List ℕ} (hb : bag b = (slots l : Multiset ℕ))
    (a : Partial M) (s : ∀ x y, M x y = M y x) :
    Fits (extract b M).card (slots l) (cells l.length) (extract b M) := by
  refine ⟨rfl,?_,?_⟩
  · have eq : ends (color b M) = b ∘ (place b a s) := by
      funext ⟨e,i⟩; cases i <;> rfl
    rw [extract,← end_bag,eq,← hb]
    exact bag_le _ _
  · intro c hc
    obtain ⟨e,_,rfl⟩ := Multiset.mem_map.mp hc
    have bound (x : ι) : b x < l.length := by
      have g : b x ∈ bag b := Multiset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
      rw [hb,← Multiset.count_pos,Multiset.coe_count,capacity] at g
      split at g <;> omega
    rw [color,cell_iff]
    exact ⟨by rcases e.property.1 with h|h; exact h.le; exact h.1.le, bound _⟩

/-- Matching representatives at a fixed rank. -/
abbrev Reps (k ι : Type*) [Field k] [Fintype ι] (n : ℕ) :=
  {M : Matrix ι ι k // Partial M ∧ (∀ x y, M x y = M y x) ∧ (∀ x, M x x = 0) ∧ M.rank = 2*n}

variable {l : List ℕ} {n : ℕ} {b : ι → ℕ}

noncomputable def profileOf (hb : bag b = (slots l : Multiset ℕ)) (M : Reps k ι n) :
    Admissible n l := by
  obtain ⟨M,a,s,t,r⟩ := M
  have h := extract_fits b hb a s
  have g := extract_rank b a s t
  rw [show (extract b M).card = n by omega] at h
  exact ⟨_,h⟩

theorem profile_count (hb : bag b = (slots l : Multiset ℕ)) (M : Reps k ι n)
    (i j : ℕ) (h : i ≤ j) : (profileOf hb M).val.count (i,j) = pairs b M.val i j :=
  extract_count b M.val i j h

theorem profile_surjective (k : Type*) [Field k] [DecidableEq k] (n : ℕ)
    (hb : bag b = (slots l : Multiset ℕ)) :
    Function.Surjective (profileOf (k := k) (n := n) hb) := by
  intro p
  obtain ⟨M,a,s,t,r,h⟩ := realize k b hb p.property
  refine ⟨⟨M,a,s,t,r⟩,counts_injective _ _ ?_⟩
  intro i j e
  exact (profile_count hb _ i j e).trans (h i j e)

theorem profile_iff (hb : bag b = (slots l : Multiset ℕ)) (M N : Reps k ι n) :
    profileOf hb M = profileOf hb N ↔ ∀ i j, i ≤ j → pairs b M.val i j = pairs b N.val i j := by
  constructor
  · intro h i j e
    rw [← profile_count hb M i j e,← profile_count hb N i j e,h]
  · intro h
    apply counts_injective
    intro i j e
    rw [profile_count hb M i j e,profile_count hb N i j e,h i j e]

/-- The orbit relation on matchings, using the criterion of Matchings.orbit_iff. -/
def sameCounts (k : Type*) [Field k] [DecidableEq k] (n : ℕ) (b : ι → ℕ) : Setoid (Reps k ι n) where
  r M N := ∀ i j, i ≤ j → pairs b M.val i j = pairs b N.val i j
  iseqv := ⟨fun _ _ _ _ => rfl,fun h i j e => (h i j e).symm,
    fun g h i j e => (g i j e).trans (h i j e)⟩

abbrev Classes (k : Type*) [Field k] [DecidableEq k] (n : ℕ) (b : ι → ℕ) :=
  Quotient (sameCounts k n b)

noncomputable def classify (k : Type*) [Field k] [DecidableEq k] (n : ℕ)
    (hb : bag b = (slots l : Multiset ℕ)) : Classes k n b ≃ Admissible n l := by
  let f : Classes k n b → Admissible n l :=
    Quotient.lift (profileOf hb) fun x y h => (profile_iff hb x y).mpr h
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ M =>
      induction y using Quotient.inductionOn with
      | _ N => exact fun h => Quotient.sound ((profile_iff hb M N).mp h)
  · intro p
    obtain ⟨M,h⟩ := profile_surjective k n hb p
    exact ⟨Quotient.mk _ M,h⟩

theorem classes_card (k : Type*) [Field k] [DecidableEq k] (n : ℕ)
    (hb : bag b = (slots l : Multiset ℕ)) : Nat.card (Classes k n b) = number n l := by
  rw [Nat.card_congr (classify k n hb),profile_card]

end LieCharTwo.SemiCounts
