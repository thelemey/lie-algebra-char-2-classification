import Mathlib

namespace LieCharTwo.Chains
open Module LinearMap Submodule
variable {k C Q : Type*} [Field k] [AddCommGroup C] [Module k C]
  [AddCommGroup Q] [Module k Q] {σ : k →+* k} [RingHomSurjective σ]

/-- Filtration for a semilinear arrow with quotient projection p. -/
def level (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) : ℕ → Submodule k C
  | 0 => ⊥
  | n+1 => ((level p F n).map F).comap p

variable {p : C →ₗ[k] Q} {F : C →ₛₗ[σ] Q}

theorem increasing (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) : Monotone (level p F) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact comap_mono (map_mono ih)

def block (S : Submodule k C) (v : ℕ → C) : ℕ → Submodule k C
  | 0 => S
  | n+1 => block S v n ⊔ k ∙ v n

def Fresh (S : Submodule k C) (v : ℕ → C) (n : ℕ) := ∀ i < n, v i ∉ block S v i

variable {S T : Submodule k C} {v w : ℕ → C} {n : ℕ}

theorem block_le : block S v n ≤ T ↔ S ≤ T ∧ ∀ i < n, v i ∈ T := by
  induction n with
  | zero => simp [block]
  | succ n ih => simp only [block,sup_le_iff,ih,span_singleton_le_iff_mem,Nat.forall_lt_succ_right,and_assoc]

theorem inside (S : Submodule k C) (v : ℕ → C) (n : ℕ) :
    S ≤ block S v n ∧ ∀ i < n, v i ∈ block S v n := block_le.mp le_rfl

theorem same_block (h : ∀ i < n, v i = w i) : block S v n = block S w n := by
  apply le_antisymm
  · exact block_le.mpr ⟨(inside ..).1,fun i hi => (h i hi).symm ▸ (inside S w n).2 i hi⟩
  · exact block_le.mpr ⟨(inside ..).1,fun i hi => (h i hi) ▸ (inside S v n).2 i hi⟩

theorem fresh_dim [FiniteDimensional k C] (h : Fresh S v n) :
    finrank k (block S v n) = finrank k S + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := h n (Nat.lt_succ_self _)
    have eq := finrank_sup_add_finrank_inf_eq (block S v n) (k ∙ v n)
    rw [(disjoint_span_singleton_of_notMem g).eq_bot,finrank_bot,add_zero,
      finrank_span_singleton (show v n ≠ 0 from fun e => g (e.symm ▸ zero_mem _)),
      ih (fun i hi => h i (by omega))] at eq
    exact eq

/-- Lift the next layer and append only vectors killed by F. -/
theorem grow [FiniteDimensional k C] (hp : Function.Surjective p)
    (ht : T = (S.map F).comap p) (st : S ≤ T)
    (hw : Fresh T w n) (hwz : ∀ i, n ≤ i → w i = 0)
    (hu : block T w n = (T.map F).comap p) :
    ∃ (m : ℕ) (v : ℕ → C), n ≤ m ∧ Fresh S v m ∧ block S v m = T ∧
      (∀ i, m ≤ i → v i = 0) ∧ ∀ i, F (v i) = p (w i) := by
  have wt (i) : p (w i) ∈ T.map F := by
    by_cases h : i < n
    · exact (show w i ∈ (T.map F).comap p by rw [← hu]; exact (inside ..).2 i h)
    rw [hwz _ (by omega),map_zero]; exact zero_mem _
  choose v hv eq using fun i => mem_map.mp (wt i)
  have fr : Fresh S v n := by
    intro i hi hx
    have g := (inside T w i).1
    have a : block S v i ≤ (block T w i |>.map p).comap F := by
      apply block_le.mpr
      constructor
      · intro x h
        obtain ⟨y,r⟩ := hp (F x)
        exact ⟨y,g (by rw [ht]; exact ⟨x,h,r.symm⟩),r⟩
      · exact fun j hj => ⟨w j,(inside ..).2 j hj,(eq j).symm⟩
    obtain ⟨z,hz,e⟩ := mem_map.mp (mem_comap.mp (a hx))
    apply hw i hi
    have sub : w i - z ∈ T := by
      rw [ht,mem_comap,map_sub,e,eq,sub_self]; exact zero_mem _
    simpa using (block T w i).add_mem (g sub) hz
  have le : block S v n ≤ T := block_le.mpr ⟨st,fun i _ => hv i⟩
  have dim := finrank_mono le
  rw [fresh_dim fr] at dim
  have sur : T.map F ≤ (block S v n).map F := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,r⟩ := hp (F x)
    have a : block T w n ≤ ((block S v n).map F).comap p := by
      refine block_le.mpr ⟨?_,fun i hi => ⟨v i,(inside ..).2 i hi,eq i⟩⟩
      rw [ht]; exact comap_mono (map_mono (inside ..).1)
    rw [hu] at a
    rw [← r]; exact a (show y ∈ (T.map F).comap p from ⟨x,hx,r.symm⟩)
  have go (m : ℕ) (hm : n ≤ m) (hm' : finrank k S + m ≤ finrank k T) :
      ∃ u : ℕ → C, Fresh S u m ∧ block S u m ≤ T ∧ (∀ i < n, u i = v i) ∧
        ∀ i < m, F (u i) = p (w i) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨v,fr,le,fun _ _ => rfl,fun i _ => eq i⟩
    | succ m hm ih =>
      obtain ⟨u,h,b,d,f⟩ := ih (by omega)
      have bad : ¬ T ≤ block S u m := by
        intro a
        have t := finrank_mono a
        rw [fresh_dim h] at t; omega
      obtain ⟨x,hx,nx⟩ := Set.not_subset.mp bad
      obtain ⟨y,hy,r⟩ := mem_map.mp (sur (mem_map_of_mem hx))
      have inc : block S v n ≤ block S u m := by
        rw [← same_block d]
        exact block_le.mpr ⟨(inside ..).1,fun i hi => (inside ..).2 i (by omega)⟩
      let z := Function.update u m (x-y)
      have old (i) (hi : i < m) : z i = u i := Function.update_of_ne hi.ne _ _
      have new : z m = x-y := Function.update_self ..
      refine ⟨z,?_,?_,fun i hi => (old i (by omega)).trans (d i hi),?_⟩
      · intro i hi
        rw [same_block (v:=z) (w:=u) (fun j hj => old j (by omega))]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
        · rw [old i l]; exact h i l
        rw [new]; exact fun a => nx (by simpa using (block S u i).add_mem a (inc hy))
      · rw [block,same_block old,new,sup_le_iff,span_singleton_le_iff_mem]
        exact ⟨b,T.sub_mem hx (b (inc hy))⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
        · rw [old i l,f i l]
        rw [new,map_sub,r,sub_self,hwz i hm,map_zero]
  let m := finrank k T - finrank k S
  obtain ⟨u,h,b,_,f⟩ := go m (by unfold m; omega) (by unfold m; omega)
  let z := fun i => if i < m then u i else 0
  have old (i) (hi : i < m) : z i = u i := by simp [z,hi]
  refine ⟨m,z,by unfold m; omega,?_,?_,fun i hi => by simp [z,hi],?_⟩
  · intro i hi
    rw [old i hi,same_block (v:=z) (w:=u) (fun j hj => old j (by omega))]
    exact h i hi
  · rw [same_block old]; apply eq_of_le_of_finrank_eq b
    rw [fresh_dim h]; unfold m; omega
  intro i; by_cases hi : i < m
  · rw [old i hi,f i hi]
  rw [hwz i (by unfold m at *; omega)]; simp [z,hi]

/-- Width of layer j, i.e. c_(j+1) in note 164. -/
noncomputable def width (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) (j : ℕ) :=
  finrank k (level p F (j+1)) - finrank k (level p F j)

def Row (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) (x : ℕ → ℕ → C) (j : ℕ) :=
  width p F (j+1) ≤ width p F j ∧ Fresh (level p F j) (x j) (width p F j) ∧
  block (level p F j) (x j) (width p F j) = level p F (j+1) ∧
  (∀ i, width p F j ≤ i → x j i = 0) ∧ ∀ i, F (x j i) = p (x (j+1) i)

theorem exhausted (h : level p F n = ⊤) {j : ℕ} (hj : n ≤ j) : level p F j = ⊤ :=
  top_unique (h ▸ increasing p F hj : ⊤ ≤ level p F j)

theorem zero_width (h : level p F n = ⊤) {j : ℕ} (hj : n ≤ j) : width p F j = 0 := by
  rw [width,exhausted h hj,exhausted h (show n ≤ j+1 by omega),Nat.sub_self]

variable [FiniteDimensional k C]

/-- Construct the entire array, padded with zeros outside the partition. -/
theorem chains (hp : Function.Surjective p) (h : level p F n = ⊤) :
    ∃ x, ∀ j, Row p F x j := by
  classical
  have build (d : ℕ) : ∃ x, ∀ j, n ≤ j+d → Row p F x j := by
    induction d with
    | zero =>
      refine ⟨0,fun j hj => ?_⟩
      simp [Row,zero_width h (show n ≤ j by omega),zero_width h (show n ≤ j+1 by omega),
        exhausted h (show n ≤ j by omega),exhausted h (show n ≤ j+1 by omega),Fresh,block]
    | succ d ih =>
      obtain ⟨x,hx⟩ := ih
      by_cases q : n ≤ d
      · exact ⟨x,fun j _ => hx j (by omega)⟩
      let a := n-(d+1)
      obtain ⟨_,f,b,z,_⟩ := hx (a+1) (by unfold a; omega)
      obtain ⟨m,u,l,r,t,e,g⟩ := grow (S:=level p F a) (F:=F) hp rfl
        (increasing p F (Nat.le_succ a)) f z b
      have eq := fresh_dim r
      rw [t] at eq
      have wm : width p F a = m := by rw [width,level,eq]; omega
      let y := Function.update x a u
      refine ⟨y,fun j hj => ?_⟩
      by_cases ha : j = a
      · subst j
        simp only [Row,y,Function.update_self,Function.update_of_ne (Nat.succ_ne_self a),wm]
        exact ⟨l,r,t,e,g⟩
      have ne : j+1 ≠ a := by unfold a at *; omega
      simpa only [Row,y,Function.update_of_ne ha,Function.update_of_ne ne] using
        hx j (by unfold a at *; omega)
  obtain ⟨x,hx⟩ := build n
  exact ⟨x,fun j => hx j (by omega)⟩

abbrev Node (d : ℕ → ℕ) (n : ℕ) := Σ j : Fin n, Fin (d j)

theorem size (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) (n : ℕ) :
    ∑ j ∈ Finset.range n, width p F j = finrank k (level p F n) := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty,level,finrank_bot]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,width]
    exact Nat.add_sub_of_le (finrank_mono (increasing p F (Nat.le_succ n)))

omit [FiniteDimensional k C] in
theorem starts (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) : level p F 1 = ker p := by
  simp [level]

omit [FiniteDimensional k C] in
theorem generated {x : ℕ → ℕ → C} (h : ∀ j, Row p F x j) (S : Submodule k C)
    (g : ∀ j < n, ∀ i < width p F j, x j i ∈ S) : level p F n ≤ S := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [← (h n).2.2.1]
    exact block_le.mpr ⟨ih (fun j hj => g j (by omega)),g n (by omega)⟩

/-- The nonzero entries of the array are a basis, with a prescribed shape. -/
theorem array_basis {x : ℕ → ℕ → C} (h : ∀ j, Row p F x j) (hn : level p F n = ⊤)
    {d : ℕ → ℕ} (e : width p F = d) :
    ∃ b : Basis (Node d n) k C, ∀ a, b a = x a.1 a.2 := by
  subst d
  let v : Node (width p F) n → C := fun a => x a.1 a.2
  have t : ⊤ ≤ span k (Set.range v) := by
    rw [← hn]
    exact generated h _ fun j hj i hi => subset_span ⟨⟨⟨j,hj⟩,⟨i,hi⟩⟩,rfl⟩
  have r : Fintype.card (Node (width p F) n) = finrank k C := by
    simp only [Node,Fintype.card_sigma,Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range,size,hn,finrank_top]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v t r,fun a => by simp [v]⟩

end LieCharTwo.Chains
