import LieCharTwo.Wall

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a b : Index 2} {x y : L}

/-- The part of X_a annihilating all simple quotients of the other two weights. -/
def nullPart (T : Frame k L 2) (a : Index 2) : Submodule k L where
  carrier := {x | x ∈ T.X a ∧ ∀ (P : T.Wall a) (V : Submodule k L),
    P.TopFactor V → ∀ w ∈ P.W, ⁅x,w⁆ ∈ V}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨Submodule.add_mem _ hx hy,fun P V m w hw => ?_⟩
    rw [add_lie]; exact V.add_mem (px P V m w hw) (py P V m w hw)
  smul_mem' := by
    rintro s x ⟨hx,px⟩
    refine ⟨Submodule.smul_mem _ s hx,fun P V m w hw => ?_⟩
    rw [smul_lie]; exact V.smul_mem s (px P V m w hw)

variable [FiniteDimensional k L] [LieAlgebra.IsSimple k L]

theorem null_proper (T : Frame k L 2) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ¬T.X a ≤ T.nullPart a := by
  obtain ⟨P⟩ := T.wall ha
  obtain ⟨V,m⟩ := P.factor (ne_bot_of_le_ne_bot (T.rank_two_support b hb) (P.odd hb hab.symm))
  intro le
  have nz : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) _ _ hab
  apply m.misses nz (by simpa)
  exact T.mixed_span ha hb hab V fun _ hx _ hy => (le hx).2 P V m _ (P.odd hb hab.symm hy)

variable [IsAlgClosed k]

theorem null_zero (rank : HasRank k L 2) (nilH : ∀ S : Frame k L 2, ¬S.Active)
    (hx : x ∈ T.X a) (hy : y ∈ T.H) : ⁅x,y⁆ ∈ T.nullPart a := by
  refine ⟨by simpa using T.bracket_mem (b := 0) hx hy,fun P V m => ?_⟩
  simpa using m.kill rank nilH T.H.zero_mem hx hy

/-- Jacobi places the image of X_a in a proper subspace of X_b. Equal
multiplicities give a kernel, hence zero action on every simple quotient. -/
theorem null_cross (rank : HasRank k L 2) (nilH : ∀ S : Frame k L 2, ¬S.Active)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hx : x ∈ T.nullPart a) (hy : y ∈ T.X b) :
    ⁅x,y⁆ ∈ T.nullPart (a+b) := by
  obtain ⟨P⟩ := T.wall ha
  obtain ⟨V,m⟩ := P.factor (ne_bot_of_le_ne_bot (T.rank_two_support b hb) (P.odd hb hab.symm))
  have into (v) (hv : v ∈ T.X a) : ⁅⁅x,y⁆,v⁆ ∈ V := by
    rw [twice_lie k,swap_lie k y ⁅x,v⁆,swap_lie k y v]
    apply V.add_mem (hx.2 P V m _ (P.lieW (P.even hv (Or.inr rfl)) (P.odd hb hab.symm hy)))
    simpa using m.kill rank nilH (T.same_mem_H hx.1 hv) (T.X a).zero_mem T.H.zero_mem y (P.odd hb hab.symm hy)
  have mem := T.bracket_mem hx.1 hy
  have add : a+b+a = b := (by decide : ∀ i j : Index 2, i+j+i = j) _ _
  let F := T.move ⟨⁅x,y⁆,mem⟩ add
  have bad : ¬Function.Injective F := by
    intro inj
    have dim : finrank k (T.X a) = finrank k (T.X b) :=
      T.rank_two_uniform rank a b ha hb (T.rank_two_support a ha) (T.rank_two_support b hb)
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    apply m.misses hb hab.symm
    intro z hz
    obtain ⟨v,e⟩ := sur ⟨z,hz⟩
    have g : ⁅⁅x,y⁆,v.val⁆ = z := (ad_apply (k := k) _ _).symm.trans (congrArg Subtype.val e)
    rw [← g]; exact into v v.2
  rw [injective_iff_map_eq_zero F] at bad
  push Not at bad
  obtain ⟨v,hv,nv⟩ := bad
  refine ⟨mem,fun Q U u => ?_⟩
  apply u.singular rank nilH (Q.even mem (Or.inr rfl)) (Q.odd ha (by simpa) v.2) (fun h => nv (Subtype.ext h))
  exact (ad_apply (k := k) _ _).symm.trans (congrArg Subtype.val hv)

/-- In the inactive branch the sum of the null parts, including X₀, is
an ideal. Projection onto X₁ shows that it cannot be the whole algebra. -/
theorem inactive_zero (T : Frame k L 2) (rank : HasRank k L 2)
    (nilH : ∀ S : Frame k L 2, ¬S.Active) : T.H = ⊥ := by
  let I := ⨆ a, T.nullPart a
  have sub (a) : T.nullPart a ≤ I := le_iSup T.nullPart a
  have h0 : T.H ≤ I := fun _ hx => sub 0 ⟨hx,fun P => (P.ne rfl).elim⟩
  have st (b : Index 2) (hb : b ≠ 0) : ∀ y ∈ T.X b, ∀ x ∈ I, ⁅y,x⁆ ∈ I := by
    intro y hy x hx
    refine Submodule.iSup_induction T.nullPart (motive := fun v => ⁅y,v⁆ ∈ I) hx ?_ (by simp) ?_
    · intro a v hv
      by_cases ha : a = 0
      · subst a; exact sub b (null_zero rank nilH hy hv.1)
      by_cases hab : a = b
      · subst a; exact h0 (T.same_mem_H hy hv.1)
      rw [swap_lie k]; exact sub (a+b) (null_cross rank nilH ha hb hab hv hy)
    · intro u v hu hv; rw [lie_add]; exact I.add_mem hu hv
  by_contra ne
  have hb : (![1,0] : Index 2) ≠ 0 := by decide
  have hab : (1 : Index 2) ≠ ![1,0] := by decide
  have top := T.stable_two one_ne_zero hb hab I (ne_bot_of_le_ne_bot ne h0) (st _ one_ne_zero) (st _ hb)
  obtain ⟨P,fix,kill⟩ := T.selector 1
  apply T.null_proper one_ne_zero hb hab
  intro x hx
  have g : x ∈ I := by rw [top]; trivial
  rw [← fix x hx]
  refine Submodule.iSup_induction T.nullPart (motive := fun v => P v ∈ T.nullPart 1) g ?_ (by simp) ?_
  · intro a v hv
    by_cases h : a = 1
    · subst a; rw [fix _ hv.1]; exact hv
    · rw [kill a h _ hv.1]; exact Submodule.zero_mem _
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv

/-- Corollary 15.3. -/
theorem rank_two_nil (rank : HasRank k L 2) (nilH : ∀ S : Frame k L 2, ¬S.Active) :
    finrank k L = 3 := by
  obtain ⟨T⟩ := rank.1
  exact T.zero_dim (T.inactive_zero rank nilH)

end LieCharTwo.Frame
