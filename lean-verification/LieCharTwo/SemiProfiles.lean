import Mathlib

namespace LieCharTwo.SemiCounts

abbrev Cell := ℕ × ℕ
abbrev Profile := Multiset Cell

/-- Each cell consumes both endpoints, also on the diagonal. -/
def used (p : Profile) := p.map Prod.fst + p.map Prod.snd

def Fits (n : ℕ) (b : List ℕ) (l : List Cell) (p : Profile) :=
  p.card = n ∧ used p ≤ (b : Multiset ℕ) ∧ ∀ e ∈ p, e ∈ l

def cells (d : ℕ) : List Cell :=
  ((List.range d) ×ˢ (List.range d)).filter fun e => e.1 ≤ e.2

theorem cells_once (d : ℕ) : (cells d).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

theorem cell_iff (i j d : ℕ) : (i,j) ∈ cells d ↔ i ≤ j ∧ j < d := by
  simp [cells]; omega

theorem spend (i : ℕ) (b : List ℕ) (u : Multiset ℕ) :
    i ::ₘ u ≤ (b : Multiset ℕ) ↔ i ∈ b ∧ u ≤ (b.erase i : List ℕ) := by
  rw [← Multiset.coe_erase]
  by_cases h : i ∈ b
  · rw [and_iff_right h,← Multiset.cons_le_cons_iff i (s:=u),Multiset.cons_erase (show i ∈ (b : Multiset ℕ) from h)]
  exact iff_of_false (fun g => h (Multiset.mem_of_le g (Multiset.mem_cons_self ..))) (fun g => h g.1)

def pay (b : List ℕ) (e : Cell) := (b.erase e.1).erase e.2

theorem take_cell (n : ℕ) (b : List ℕ) (l : List Cell) (e : Cell) (p : Profile) :
    Fits (n+1) b (e::l) (e ::ₘ p) ↔
    (e.1 ∈ b ∧ e.2 ∈ b.erase e.1) ∧ Fits n (pay b e) (e::l) p := by
  have t : used (e ::ₘ p) = e.1 ::ₘ e.2 ::ₘ used p := by simp [used,Multiset.cons_swap]
  simp only [Fits,Multiset.card_cons,Nat.succ.injEq,t,spend,pay,Multiset.mem_cons]
  simp [or_imp,forall_and]; tauto

abbrev Search := List ℕ → List Cell → List Profile

def scan (u : Search) (b : List ℕ) : List Cell → List Profile
  | [] => []
  | e :: l => scan u b l ++ if e.1 ∈ b ∧ e.2 ∈ b.erase e.1 then
      (u (pay b e) (e::l)).map (e ::ₘ ·) else []

def enum : ℕ → Search
  | 0 => fun _ _ => [0]
  | n+1 => scan (enum n)

theorem enum_spec (n : ℕ) (b : List ℕ) (l : List Cell) (p : Profile) :
    p ∈ enum n b l ↔ Fits n b l p := by
  induction n generalizing b l p with
  | zero =>
    simp only [enum,List.mem_singleton,Fits,Multiset.card_eq_zero]
    exact ⟨by rintro rfl; simp [used],And.left⟩
  | succ n ih =>
    induction l with
    | nil =>
      rw [enum,scan]
      refine iff_of_false (by simp) ?_
      rintro ⟨t,_,g⟩
      obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.card)
      exact List.not_mem_nil (g e he)
    | cons e l il =>
      rw [enum,scan,List.mem_append]
      rw [enum] at il
      constructor
      · rintro (h|h)
        · obtain ⟨d,r,t⟩ := il.mp h
          exact ⟨d,r,fun a g => List.mem_cons_of_mem _ (t a g)⟩
        split at h
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
          exact (take_cell ..).mpr ⟨by assumption,(ih ..).mp hq⟩
        contradiction
      intro h
      by_cases t : e ∈ p
      · obtain ⟨q,rfl⟩ := Multiset.exists_cons_of_mem t
        obtain ⟨d,r⟩ := (take_cell ..).mp h
        right; rw [ite_eq_left d]; exact List.mem_map.mpr ⟨q,(ih ..).mpr r,rfl⟩
      left; refine il.mpr ⟨h.1,h.2.1,fun a g => ?_⟩
      exact (List.mem_cons.mp (h.2.2 a g)).resolve_left (by rintro rfl; contradiction)

theorem enum_once (n : ℕ) (b : List ℕ) {l : List Cell} (hl : l.Nodup) :
    (enum n b l).Nodup := by
  induction n generalizing b l with
  | zero => simp [enum]
  | succ n ih =>
    induction l with
    | nil => simp [enum,scan]
    | cons e l il =>
      obtain ⟨t,r⟩ := List.nodup_cons.mp hl
      rw [enum,scan]; split
      · apply List.nodup_append.mpr
        refine ⟨il r,(ih _ hl).map (fun _ _ h => (Multiset.cons_inj_right e).mp h),?_⟩
        intro p hp q hq eq
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
        subst p
        exact t (((enum_spec (n+1) b l _).mp hp).2.2 e (Multiset.mem_cons_self ..))
      rw [List.append_nil]; exact il r

/-- A list of block sizes becomes a multiset of available block numbers. -/
def slots (b : List ℕ) := (List.range b.length).flatMap fun i => List.replicate b[i]! i

abbrev Admissible (n : ℕ) (b : List ℕ) := {p : Profile // Fits n (slots b) (cells b.length) p}

def number (n : ℕ) (b : List ℕ) := (enum n (slots b) (cells b.length)).length

def options (n : ℕ) (b : List ℕ) : Finset Profile :=
  ⟨enum n (slots b) (cells b.length),enum_once _ _ (cells_once _)⟩

def optionEquiv (n : ℕ) (b : List ℕ) : Admissible n b ≃ ↥(options n b) :=
  Equiv.subtypeEquivRight fun _ => (enum_spec ..).symm

instance (n : ℕ) (b : List ℕ) : Finite (Admissible n b) :=
  Finite.of_injective _ (optionEquiv n b).injective

theorem profile_card (n : ℕ) (b : List ℕ) : Nat.card (Admissible n b) = number n b := by
  rw [Nat.card_congr (optionEquiv n b),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

/-- The selected length contributes its own singleton block. -/
def splitBlock (b : List ℕ) (j : ℕ) := b.take j ++
  (if b[j]! ≤ 1 then [1] else [1,b[j]! - 1]) ++ b.drop (j+1)

def quota (s : ℕ) := s / 2 + 1 - (s-3)

theorem quota_iff (s k : ℕ) : (∃ i : Fin (quota s), k = s-3+i.val) ↔ s-3 ≤ k ∧ k ≤ s/2 := by
  constructor
  · rintro ⟨i,rfl⟩; have h := i.isLt; unfold quota at h; omega
  · rintro ⟨a,d⟩; exact ⟨⟨k-(s-3),by unfold quota; omega⟩,by simp; omega⟩

abbrev Decoration (s : ℕ) (b : List ℕ) := Σ j : Fin b.length, Σ i : Fin (quota s),
  Admissible (s-3+i.val) (splitBlock b j)

def weight (s : ℕ) (b : List ℕ) := ((List.range b.length).map fun j =>
  ((List.range (quota s)).map fun i => number (s-3+i) (splitBlock b j)).sum).sum

theorem sum_range (n : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin n, f i = ((List.range n).map f).sum := by
  rw [← Finset.sum_range,← List.sum_toFinset f List.nodup_range,List.toFinset_range]

theorem weight_card (s : ℕ) (b : List ℕ) : Nat.card (Decoration s b) = weight s b := by
  simp only [Decoration,Nat.card_sigma,profile_card,weight,← sum_range]

theorem capacity (b : List ℕ) (i : ℕ) :
    (slots b).count i = if i < b.length then b[i]! else 0 := by
  rw [slots,List.count_flatMap,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp [List.count_replicate]

theorem fits_iff (n : ℕ) (b : List ℕ) (p : Profile) :
    Fits n (slots b) (cells b.length) p ↔ p.card = n ∧
      (∀ i, (p.map Prod.fst).count i + (p.map Prod.snd).count i ≤
        if i < b.length then b[i]! else 0) ∧
      ∀ e ∈ p, e.1 ≤ e.2 ∧ e.2 < b.length := by
  simp only [Fits,used,Multiset.le_iff_count,Multiset.count_add,Multiset.coe_count,capacity]
  have t (e : Cell) := cell_iff e.1 e.2 b.length
  simp only [t]

set_option maxHeartbeats 2000000 in
theorem weights : [weight 3 [3],weight 4 [1,1,1,1],weight 5 [2,3],weight 6 [1,1,1,1,1,1]] =
    [3,36,10,90] := by decide +kernel

end LieCharTwo.SemiCounts
