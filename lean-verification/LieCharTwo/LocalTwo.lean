import LieCharTwo.Sections

namespace LieCharTwo.Frame
open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} [LieAlgebra.IsSimple k L]

/-- An inner toral basis element suffices for activity. -/
theorem active_of_inner {i : Fin 2} (h : T.op i ∈ LinearMap.range (ad k L)) : T.Active := by
  obtain ⟨t,ht⟩ := h
  have t0 : t ∈ T.H := by
    intro j
    simp only [Pi.zero_apply,map_zero,zero_smul]
    apply simple_ad_injective (k := k)
    rw [← bracket_ad,ht,map_zero]
    ext x; rw [LieDerivation.lie_apply,T.commute,sub_self,LieDerivation.zero_apply]
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp (T.rank_two_support 1 one_ne_zero)
  refine ⟨1,one_ne_zero,t,t0,v,hv,nv,1,one_ne_zero,?_⟩
  rw [← ad_apply (k := k),ht]
  simpa using hv i

variable [FiniteDimensional k L]

/-- An invertible action by an element of J_a would keep X_a and J_a inside
every term of the derived series of any subalgebra containing X_a. -/
theorem singular_of_solvable (h : ∀ a, a ≠ 0 → ∃ S : LieSubalgebra k L,
    T.X a ≤ S.toSubmodule ∧ LieAlgebra.IsSolvable S) : T.SingularSections := by
  intro a ha t ht
  obtain ⟨S,hs,sol⟩ := h a ha
  by_contra! no
  let A := T.move (a := 0) (b := a) ⟨t,(T.normal a).1 ht⟩ (zero_add a)
  have onto : Function.Surjective A := by
    apply LinearMap.injective_iff_surjective.mp
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    apply no _ x.2 (fun e => ne (Subtype.ext e))
    rw [← ad_apply (k := k)]; exact congrArg Subtype.val hx
  let D (n : ℕ) := (LieAlgebra.derivedSeries k S n).toSubmodule.map S.subtype
  have bracket (n : ℕ) (x y : S) (hx : x ∈ LieAlgebra.derivedSeries k S n)
      (hy : y ∈ LieAlgebra.derivedSeries k S n) : ⁅x.val,y.val⁆ ∈ D (n+1) := by
    unfold D LieAlgebra.derivedSeries
    rw [LieAlgebra.derivedSeriesOfIdeal_succ]
    exact ⟨⁅x,y⁆,LieSubmodule.lie_mem_lie (I := LieAlgebra.derivedSeries k S n)
      (N := LieAlgebra.derivedSeries k S n) hx hy,rfl⟩
  have step (n : ℕ) {u v} (hu : u ∈ D n) (hv : v ∈ D n) : ⁅u,v⁆ ∈ D (n+1) := by
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    exact bracket n x y hx hy
  have jj (U : Submodule k L) (g : ∀ x ∈ T.X a, ∀ y ∈ T.X a, ⁅x,y⁆ ∈ U) : T.J a ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩; exact g _ hx _ hy
  have keep (n) : T.X a ≤ D n ∧ T.J a ≤ D n := by
    induction n with
    | zero =>
      have g : S.toSubmodule ≤ D 0 := fun x hx => ⟨⟨x,hx⟩,show (⟨x,hx⟩ : S) ∈ (⊤ : LieIdeal k S) from trivial,rfl⟩
      exact ⟨hs.trans g, jj _ (fun x hx y hy => g (S.lie_mem (hs hx) (hs hy)))⟩
    | succ n ih =>
      refine ⟨?_,jj _ (fun x hx y hy => step n (ih.1 hx) (ih.1 hy))⟩
      intro v hv
      obtain ⟨u,hu⟩ := onto ⟨v,hv⟩
      have e : ad k L t u = v := congrArg Subtype.val hu
      rw [ad_apply] at e
      rw [← e]; exact step n (ih.2 ht) (ih.1 u.2)
  obtain ⟨n,hn⟩ := (LieAlgebra.isSolvable_iff k S).mp sol
  apply T.rank_two_support _ ha
  apply bot_unique
  have g : D n = ⊥ := by simp [D,hn]
  exact (keep n).1.trans g.le

variable [IsAlgClosed k]

/-- The nonzero centralizer case of Note 22 from two local inputs. -/
theorem numeric_active (rank : HasRank k L 2) (sec : T.SingularSections) (act : T.Active) :
    T.Uniform ∧ (∀ d, T.Full d → Even d ∧ 2^(d/2) ∣ 2*d) ∧
    (∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d) ∧ ∀ i, T.op i ∈ LinearMap.range (ad k L) := by
  obtain ⟨C⟩ := characters_of_sections rank sec act
  exact ⟨C.forms.uniform,C.forms.flag,C.forms.bound,C.forms.inner⟩

/-- One inner generator is enough when the one-sections are solvable. -/
theorem numeric_inner (rank : HasRank k L 2) {i : Fin 2}
    (hi : T.op i ∈ LinearMap.range (ad k L)) (sol : ∀ a, a ≠ 0 → ∃ S : LieSubalgebra k L,
      T.X a ≤ S.toSubmodule ∧ LieAlgebra.IsSolvable S) :
    T.Uniform ∧ (∀ d, T.Full d → Even d ∧ 2^(d/2) ∣ 2*d) ∧
    (∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d) ∧ ∀ j, T.op j ∈ LinearMap.range (ad k L) :=
  numeric_active rank (singular_of_solvable sol) (active_of_inner hi)

end LieCharTwo.Frame
