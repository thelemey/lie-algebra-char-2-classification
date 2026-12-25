import LieCharTwo.MatchingRanks

namespace LieCharTwo.Matchings
open Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [LinearOrder ι] [DecidableEq k]
  {b : ι → ℕ} {M M' : Matrix ι ι k}

/- Extend a color-preserving partial bijection by transpositions in each block. -/
omit [Fintype ι] [LinearOrder ι] in
theorem align {α : Type*} [Fintype α] {u v : α → ι} (a : Function.Injective u)
    (d : Function.Injective v) (h : ∀ i, b (u i) = b (v i)) :
    ∃ p : Equiv.Perm ι, (∀ x, b (p x) = b x) ∧ ∀ i, p (u i) = v i := by
  classical
  have step (s : Finset α) : ∃ p : Equiv.Perm ι, (∀ x, b (p x) = b x) ∧ ∀ i ∈ s, p (u i) = v i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _,fun _ => rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p,hp,e⟩ := ih
      refine ⟨p.trans (Equiv.swap (p (u i)) (v i)),?_,?_⟩
      · intro x
        simp only [Equiv.trans_apply,Equiv.swap_apply_def]
        split_ifs <;> grind
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|g
        · simp
        have ne : j ≠ i := fun t => hi (t ▸ g)
        exact (Equiv.swap_apply_of_ne_of_ne (p.injective.ne (a.ne ne))
          (by rw [e j g]; exact d.ne ne)).trans (e j g)
  simpa using step Finset.univ

def Before (b : ι → ℕ) (u v : ι) := b u < b v ∨ (b u = b v ∧ u < v)

abbrev Edge (b : ι → ℕ) (M : Matrix ι ι k) :=
  { e : ι × ι // Before b e.1 e.2 ∧ M e.1 e.2 ≠ 0 }

def color (b : ι → ℕ) (M : Matrix ι ι k) (e : Edge b M) : ℕ × ℕ := (b e.val.1,b e.val.2)

open scoped Classical

theorem fiber (b : ι → ℕ) (M : Matrix ι ι k) (i j : ℕ) :
    Fintype.card {e : Edge b M // color b M e = (i,j)} = if i ≤ j then pairs b M i j else 0 := by
  let P := fun e : ι × ι => Before b e.1 e.2 ∧ M e.1 e.2 ≠ 0
  let Q := fun e : ι × ι => (b e.1,b e.2) = (i,j)
  have t := Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)
  refine t.trans ?_
  have a := Finset.sum_boole (R:=ℕ) (fun x => P x ∧ Q x) Finset.univ
  simp only [Nat.cast_id] at a
  rw [Fintype.card_subtype,← a]
  simp only [P,Q,Before,Prod.mk.injEq]
  by_cases q : i ≤ j
  · rw [ite_eq_left q,pairs]
    split
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      split_ifs <;> grind
    · apply Finset.sum_congr rfl; intro e _; split_ifs <;> grind
  · rw [ite_eq_right q]; apply Finset.sum_eq_zero; intro e _; split <;> grind

theorem match_edges (h : ∀ i j, i ≤ j → pairs b M i j = pairs b M' i j) :
    ∃ f : Edge b M ≃ Edge b M', ∀ e, color b M' (f e) = color b M e := by
  have t (r : ℕ × ℕ) : Fintype.card {e : Edge b M // color b M e = r} =
      Fintype.card {e : Edge b M' // color b M' e = r} := by
    rcases r with ⟨i,j⟩
    rw [fiber,fiber]; split <;> simp_all
  let f := fun r => Fintype.equivOfCardEq (t r)
  refine ⟨(Equiv.sigmaFiberEquiv (color b M)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (color b M'))),?_⟩
  exact fun e => (f _ ⟨e,rfl⟩).property

def tip (e : Edge b M × Bool) : ι := if e.2 then e.1.val.1 else e.1.val.2

omit [Fintype ι] [DecidableEq k] in
theorem distinct (a : Partial M) (s : ∀ x y, M x y = M y x) :
    Function.Injective (tip (b:=b) (M:=M)) := by
  rintro ⟨⟨⟨x,y⟩,h,r⟩,i⟩ ⟨⟨⟨u,v⟩,g,t⟩,j⟩
  simp only [tip,Prod.mk.injEq,Subtype.mk.injEq]
  change Before b x y at h
  change Before b u v at g
  change M x y ≠ 0 at r
  change M u v ≠ 0 at t
  have t' : M v u ≠ 0 := by rwa [s]
  have i1 := (a _ _ r).2.1
  have i2 := (a _ _ r).2.2
  unfold Before at *
  cases i <;> cases j <;> simp <;> grind

omit [Fintype ι] [DecidableEq k] in
theorem adjacency (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0) (u v : ι) :
    M u v ≠ 0 ↔ ∃ e : Edge b M, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u) := by
  constructor
  · intro r
    by_cases q : Before b u v
    · exact ⟨⟨(u,v),q,r⟩,.inl ⟨rfl,rfl⟩⟩
    have d : Before b v u := by unfold Before at *; grind
    exact ⟨⟨(v,u),d,by simpa [s v u] using r⟩,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨e,he⟩
  have t := e.property.2
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  · rwa [s]

theorem permute (a : Partial M) (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0)
    (a' : Partial M') (s' : ∀ x y, M' x y = M' y x) (z' : ∀ x, M' x x = 0)
    (h : ∀ i j, i ≤ j → pairs b M i j = pairs b M' i j) :
    ∃ p : Equiv.Perm ι, (∀ x, b (p x) = b x) ∧ ∀ u v, M' (p u) (p v) = M u v := by
  obtain ⟨f,hf⟩ := match_edges h
  let q := Equiv.prodCongr f (Equiv.refl Bool)
  have t (e : Edge b M × Bool) : b (tip e) = b (tip (q e)) := by
    rcases e with ⟨e,i⟩
    cases i
    · exact congrArg Prod.snd (hf e).symm
    · exact congrArg Prod.fst (hf e).symm
  obtain ⟨p,hp,r⟩ := align (distinct a s) ((distinct a' s').comp q.injective) t
  have l (e) : (f e).val.1 = p e.val.1 := (r (e,true)).symm
  have d (e) : (f e).val.2 = p e.val.2 := (r (e,false)).symm
  refine ⟨p,hp,fun u v => ?_⟩
  have eq : M' (p u) (p v) ≠ 0 ↔ M u v ≠ 0 := by
    rw [adjacency (b:=b) s' z',adjacency (b:=b) s z,← f.exists_congr_right]
    simp only [l,d,p.injective.eq_iff]
  by_cases ne : M u v = 0
  · simp [ne] at eq; exact eq.trans ne.symm
  exact ((a' _ _ (eq.mpr ne)).1).trans (a _ _ ne).1.symm

/-- Note 200, §1: the complete flag-orbit criterion on matching representatives. -/
theorem orbit_iff (a : Partial M) (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0)
    (a' : Partial M') (s' : ∀ x y, M' x y = M' y x) (z' : ∀ x, M' x x = 0) :
    (∃ (g f : Matrix ι ι k) (c : k), Upper b g ∧ Upper b f ∧ f*g = 1 ∧ c ≠ 0 ∧
      M' = c • (g * M * gᵀ)) ↔ ∀ i j, i ≤ j → pairs b M i j = pairs b M' i j := by
  constructor
  · rintro ⟨g,f,c,h,t,r,n,e⟩ i j _
    rw [necessary a s z a' s' z' h t r n e]
  intro h
  obtain ⟨p,hp,r⟩ := permute a s z a' s' z' h
  let g : Matrix ι ι k := of fun x y => if x = p y then 1 else 0
  refine ⟨g,gᵀ,1,?_,?_,?_,one_ne_zero,?_⟩
  · intro x y l; exact ite_eq_right (show x ≠ p y from fun e => by rw [e,hp] at l; omega)
  · intro x y l; exact ite_eq_right (show y ≠ p x from fun e => by rw [e,hp] at l; omega)
  · ext x y
    simp [Matrix.mul_apply,g,Matrix.one_apply,Function.swap,eq_comm]
  · rw [one_smul]; ext x y
    obtain ⟨i,rfl⟩ := p.surjective x
    obtain ⟨j,rfl⟩ := p.surjective y
    simp [r,g,Matrix.mul_apply]

end LieCharTwo.Matchings
