import LieCharTwo.CubicCriterion

namespace LieCharTwo.WeightIdeals

open Module CubicCriterion

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
variable (T : Frame k L n)

/-- The projections onto simultaneous weights split every ordinary ideal. -/
theorem split_ideal (U : LieIdeal k L) (P : Submodule k L)
    (incl : ∀ a, ∀ x ∈ T.X a, x ∈ U → x ∈ P) : U.toSubmodule ≤ P := by
  have stable (A : LieDerivation k L L) (h : Generated A) : ∀ x ∈ U, A x ∈ U := by
    induction h with
    | base y => intro x hx; rw [ad_apply]; exact U.lie_mem hx
    | add _ _ p q => exact fun x hx => U.add_mem (p x hx) (q x hx)
    | smul r _ p => exact fun x hx => U.smul_mem r (p x hx)
    | bracket _ _ p q => exact fun x hx => U.sub_mem (p _ (q x hx)) (q _ (p x hx))
    | sq _ p => exact fun x hx => p _ (p x hx)
  have split : ∀ s : Finset (Fin n), ∀ (a : Index n) (x : L), x ∈ U →
      (∀ j, j ∉ s → T.op j x = scalar k (a j) • x) → x ∈ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun a x hx h => incl a x (fun j => h j (by simp)) hx
    | @insert i s _ ih =>
      intro a x mem h
      have hx (j : Fin n) (hj : j ∉ s) (hji : j ≠ i) := h j (by simp [hj,hji])
      have m := stable _ (T.inside i) x mem
      have u : T.op i x ∈ P := by
        apply ih (Function.update a i 1) _ m
        intro j hj
        by_cases hji : j = i
        · subst j; simp [T.idem]
        · rw [Function.update_of_ne hji,T.commute,hx j hj hji,map_smul]
      have v : x - T.op i x ∈ P := by
        apply ih (Function.update a i 0) _ (U.sub_mem mem m)
        intro j hj
        by_cases hji : j = i
        · subst j; simp [T.idem]
        · rw [Function.update_of_ne hji,map_sub,T.commute j i,hx j hj hji,map_smul,smul_sub]
      simpa using P.add_mem v u
  exact fun x hx => split Finset.univ 0 x hx (by simp)

theorem diagonal (self : T.SelfCentralizing) {x y : L} (hx : x ∈ T.H) (hy : y ∈ T.H) :
    ⁅x,y⁆ = 0 := by
  have z (w : L) (hw : w ∈ T.H) (i : Fin n) : T.op i w = 0 := by simpa using hw i
  have h : ad k L x ∈ T.C := by
    refine ⟨ad_mem x,fun i => ?_⟩
    rw [bracket_ad,z x hx,map_zero]
  rw [← ad_apply (k := k)]
  have all : ∀ A ∈ Submodule.span k (Set.range T.op), A y = 0 := by
    intro A m
    induction m using Submodule.span_induction with
    | mem A u => obtain ⟨i,rfl⟩ := u; exact z _ hy i
    | zero => rfl
    | add _ _ _ _ p q => rw [LieDerivation.add_apply,p,q,add_zero]
    | smul r _ _ p => rw [LieDerivation.smul_apply,p,smul_zero]
  exact all _ (self _ h)

/-- An ideal missing each nonzero weight is central. -/
theorem missing (self : T.SelfCentralizing) (U : LieIdeal k L)
    (miss : ∀ a, a ≠ 0 → ∀ x ∈ T.X a, x ∈ U → x = 0) :
    ∀ x ∈ U, ad k L x = 0 := by
  have sub : U.toSubmodule ≤ T.H := by
    apply split_ideal T
    intro a x hx h
    by_cases ha : a = 0
    · subst a; exact hx
    rw [miss a ha x hx h]; exact T.H.zero_mem
  intro x hx
  have le : (⊤ : LieIdeal k L).toSubmodule ≤ LinearMap.ker (ad k L x).toLinearMap := by
    apply split_ideal T
    intro a y hy _
    change ad k L x y = 0
    rw [ad_apply]
    by_cases ha : a = 0
    · subst a; exact diagonal T self (sub hx) hy
    apply miss a ha
    · intro i
      have z : T.op i x = 0 := by simpa using sub hx i
      rw [LieDerivation.apply_lie_eq_add,z,zero_lie,add_zero,hy i,lie_smul]
    · rw [← lie_skew]; exact U.neg_mem (U.lie_mem hx)
  ext y
  exact le (x := y) trivial

/-- One nonzero vector in a weight forces every other nonzero weight into U. -/
theorem propagate (pairs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b))
    (U : LieIdeal k L) {a b : Index n} (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b)
    {x : L} (hx : x ∈ T.X a) (mem : x ∈ U) (nx : x ≠ 0) : T.X b ≤ U.toSubmodule := by
  obtain ⟨y,_,c,nc,h⟩ := pairs a b ha hb ne x hx nx
  have q : ⁅x,y⁆ ∈ U := by rw [← lie_skew]; exact U.neg_mem (U.lie_mem mem)
  intro v hv
  have e : c • v ∈ U := by rw [← h v hv,← lie_skew]; exact U.neg_mem (U.lie_mem q)
  simpa [smul_smul,nc] using U.smul_mem c⁻¹ e

/-- If all nonzero weights lie in U, the quotient is abelian. -/
theorem contains (self : T.SelfCentralizing) (U : LieIdeal k L)
    (all : ∀ a, a ≠ 0 → T.X a ≤ U.toSubmodule) :
    ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ ≤ U := by
  have s : (⊤ : LieIdeal k L).toSubmodule ≤ T.H ⊔ U.toSubmodule := by
    apply split_ideal T
    intro a x hx _
    by_cases h : a = 0
    · subst a; exact (le_sup_left : T.H ≤ T.H ⊔ U.toSubmodule) hx
    exact (le_sup_right : U.toSubmodule ≤ T.H ⊔ U.toSubmodule) (all a h hx)
  apply (LieSubmodule.lie_le_iff _ _ _).mpr
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (s hx)
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (s hy)
  rw [lie_add,add_lie,diagonal T self ha hv,zero_add]
  apply U.add_mem _ (U.lie_mem hw)
  rw [← lie_skew]; exact U.neg_mem (U.lie_mem hb)

/-- Notes 209 and 214. A noncentral ideal contains the derived algebra. -/
theorem alternative (self : T.SelfCentralizing) {d : ℕ} (full : T.Full d)
    (two : ∀ a : Index n, ∃ b, b ≠ 0 ∧ a ≠ b)
    (pairs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b))
    (U : LieIdeal k L) :
    (∀ x ∈ U, ad k L x = 0) ∨ ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ ≤ U := by
  by_cases h : ∀ a, a ≠ 0 → ∀ x ∈ T.X a, x ∈ U → x = 0
  · exact Or.inl (missing T self U h)
  push Not at h
  obtain ⟨a,ha,x,hx,mem,ne⟩ := h
  have other := fun b hb hab => propagate T pairs U ha (b := b) hb hab hx mem ne
  right
  apply contains T self
  intro c hc
  by_cases e : a = c
  · subst c
    obtain ⟨b,hb,diff⟩ := two a
    have big : T.X b ≠ ⊥ := by
      intro zero
      have g := full.2 b hb
      rw [Frame.mult,zero,finrank_bot] at g
      exact (Nat.ne_of_gt full.1) g.symm
    obtain ⟨y,hy,ny⟩ := (Submodule.ne_bot_iff _).mp big
    exact propagate T pairs U hb ha diff.symm hy (other b hb diff hy) ny
  exact other c hc e

theorem simple (self : T.SelfCentralizing) {d : ℕ} (full : T.Full d)
    (two : ∀ a : Index n, ∃ b, b ≠ 0 ∧ a ≠ b)
    (pairs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b))
    (faith : Function.Injective (ad k L))
    (perfect : ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ = ⊤) : LieAlgebra.IsSimple k L := by
  constructor
  · intro U
    rcases alternative T self full two pairs U with h | h
    · left; exact bot_unique fun x hx => faith ((h x hx).trans (map_zero _).symm)
    · rw [perfect] at h; exact Or.inr (top_unique h)
  · intro ab
    obtain ⟨a,ha,_⟩ := two 0
    have z : T.X a = ⊥ := by
      apply bot_unique
      intro x _
      apply faith
      ext y
      rw [ad_apply,ab.trivial,map_zero]; rfl
    have g := full.2 a ha
    rw [Frame.mult,z,finrank_bot] at g
    exact (Nat.ne_of_gt full.1) g.symm

/-- Concrete reduction to Jacobi, inner squares, the action table, pair tests and perfection. -/
theorem model [FiniteDimensional k L] [IsAlgClosed k] (z : k) (hz : z^3 = z+1)
    (b : Basis SixSpectrum.I k L) (x : L)
    (sq : ∀ i, square (ad k L (b i)) ∈ LinearMap.range (ad k L))
    (h : LinearMap.toMatrix b b (ad k L x).toLinearMap =
      (PackedEight.mat z SixSpectrum.operatorT).transpose)
    (pairs : ∀ t u : k, t^8 = t → u^8 = u → t ≠ 0 → u ≠ 0 → t ≠ u →
      Detected (End.eigenspace (ad k L x).toLinearMap t)
        (End.eigenspace (ad k L x).toLinearMap u))
    (perfect : ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ = ⊤) :
    LieAlgebra.IsSimple k L ∧ HasRank k L 3 ∧ ∃ S : Frame k L 3,
      S.SelfCentralizing ∧ finrank k S.H = 3 ∧ S.Full 8 ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (S.X a) (S.X b) := by
  obtain ⟨faith,rank,S,self,d,full,test⟩ := rank_three z hz b x sq h pairs
  exact ⟨simple S self full (by decide) test faith perfect,rank,S,self,d,full,test⟩

end LieCharTwo.WeightIdeals
