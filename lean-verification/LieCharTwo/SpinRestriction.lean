import LieCharTwo.FlagPairs

namespace LieCharTwo.SpinRestriction

open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m : ℕ}

def common (E : Fin m → End k V) : Submodule k V := ⨅ i, ker (E i)

theorem mem_common {E : Fin m → End k V} (x : V) : x ∈ common E ↔ ∀ i, E i x = 0 :=
  Submodule.mem_iInf _

variable [FiniteDimensional k V]

theorem half (D B : End k V) (sq : ∀ x, D (D x) = 0)
    (h : ∀ x, D (B x) = B (D x) + x) : finrank k V = 2 * finrank k (ker D) := by
  have t : range D = ker D := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact sq x
    · intro x hx
      exact ⟨B x, by rw [h, show D x = 0 from hx, map_zero, zero_add]⟩
  rw [← D.finrank_range_add_finrank_ker, t, two_mul]

/-- Exact joint nullity in the square-zero case of the flag argument of note 22. -/
theorem nullity {E F : Fin m → End k V} (h : FlagPairs E F) (sq : ∀ i x, E i (E i x) = 0) :
    finrank k V = 2^m * finrank k (common E) := by
  induction m generalizing V with
  | zero => rw [show common E = ⊤ by ext x; simp [mem_common], finrank_top, pow_zero, one_mul]
  | succ m ih =>
    let K := ker (E 0)
    have he (i : Fin m) (x : V) (hx : x ∈ K) : E i.succ x ∈ K := by
      change E 0 (E i.succ x) = 0
      rw [(h 0 _ (Fin.zero_le _) x).1, show E 0 x = 0 from hx, map_zero]
    have hf (i : Fin m) (x : V) (hx : x ∈ K) : F i.succ x ∈ K := by
      change E 0 (F i.succ x) = 0
      rw [(h 0 _ (Fin.zero_le _) x).2, show E 0 x = 0 from hx, map_zero,
        ite_eq_right (Fin.succ_ne_zero i).symm, add_zero]
    have tail : FlagPairs (fun i : Fin m => E i.succ) (fun j => F j.succ) := by
      intro i j hij x
      simpa only [Fin.succ_inj] using h i.succ j.succ (Nat.succ_le_succ hij) x
    let T := fun i : Fin m => (E i.succ).restrict (he i)
    have dim : finrank k K = 2^m * finrank k (common T) :=
      ih (tail.restrict K he hf) (fun i x => Subtype.ext (sq i.succ x))
    have g : common E = (common T).map K.subtype := by
      ext x
      rw [mem_common, Fin.forall_fin_succ]
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨⟨x,hx⟩, (mem_common _).mpr (fun i => Subtype.ext (hy i)), rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property, fun i => congrArg Subtype.val ((mem_common _).mp hy i)⟩
    have dim' : finrank k V = 2 * finrank k K :=
      half (E 0) (F 0) (sq 0) fun x => by simpa using (h 0 0 le_rfl x).2
    rw [dim', dim, g, Submodule.finrank_map_subtype_eq, pow_succ', mul_assoc]

theorem isotropic (U : Submodule k V) (P : V →ₗ[k] Dual k V) (hp : Function.Injective P)
    (hz : ∀ x ∈ U, ∀ y ∈ U, P x y = 0) : 2 * finrank k U ≤ finrank k V := by
  have h : U.map P ≤ U.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (hz _ hx)
  have t := Submodule.finrank_mono h
  rw [← (Submodule.equivMapOfInjective P hp U).finrank_eq] at t
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

/-- Note 255 (2). The bound on m also follows from the joint nullity alone. -/
theorem six {E F : Fin m → End k V} (h : FlagPairs E F) (sq : ∀ i x, E i (E i x) = 0)
    (d : finrank k V = 8) (U : Submodule k V) (P : V →ₗ[k] Dual k V) (hp : Function.Injective P)
    (hz : ∀ x ∈ U, ∀ y ∈ U, P x y = 0) (kill : ∀ i, ∀ x ∈ U, E i x = 0) :
    m ≤ 3 ∧ 1 + m + finrank k U ≤ 6 ∧ (1 + m + finrank k U = 6 ↔ m = 1 ∧ finrank k U = 4) := by
  have t := nullity h sq
  rw [d] at t
  have u := isotropic U P hp hz
  have v := Submodule.finrank_mono (show U ≤ common E from
    fun x hx => (mem_common _).mpr fun i => kill i x hx)
  have w : 2^m ≤ 8 := Nat.le_of_dvd (by decide) ⟨_, t⟩
  have b : m ≤ 3 := by
    by_contra! e
    have g : (2:ℕ)^4 ≤ 2^m := Nat.pow_le_pow_right (by decide) e
    omega
  interval_cases m <;> norm_num at t ⊢ <;> omega

variable {C W ι : Type*} [AddCommGroup C] [Module k C] [FiniteDimensional k C]
  [AddCommGroup W] [Module k W]

omit [FiniteDimensional k C] [FiniteDimensional k V] in
/-- The first-order equation for a lift u + εv in the moving kernel. -/
theorem tangent (f df : C →ₗ[k] V) (lift : ∀ u ∈ ker f, ∃ v, df u + f v = 0) :
    ∀ u ∈ ker f, df u ∈ range f := by
  intro u hu
  obtain ⟨v,hv⟩ := lift u hu
  exact ⟨-v, by rw [map_neg, eq_neg_of_add_eq_zero_left hv]⟩

omit [FiniteDimensional k V] in
/-- The restrictions on the other cosets only need to separate the kernel. -/
theorem exact_rank (f : C →ₗ[k] V) (g : ι → ker f →ₗ[k] W) (mom : ι → W → Submodule k V)
    (upper : finrank k (range f) ≤ 6) (sep : ∀ u, (∀ i, g i u = 0) → u = 0)
    (inc : ∀ i u, mom i (g i u) ≤ range f)
    (lower : ∀ i u, g i u ≠ 0 → 6 ≤ finrank k (mom i (g i u))) :
    finrank k (range f) = min (finrank k C) 6 := by
  have t := finrank_range_add_finrank_ker f
  by_cases h : finrank k (range f) < 6
  · have z : ker f = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      suffices (⟨x,hx⟩ : ker f) = 0 from congrArg Subtype.val this
      apply sep
      intro i
      by_contra e
      exact (not_le.mpr h) ((lower _ _ e).trans (Submodule.finrank_mono (inc _ _)))
    rw [z, finrank_bot] at t
    omega
  · omega

omit [FiniteDimensional k V] in
/-- When b > 6, the map to a line is given in the model by the seven moment coordinates. -/
theorem one_direction {D : Type*} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    (line : finrank k D = 1) (f : C →ₗ[k] V) (g : ι → ker f →ₗ[k] W)
    (large : 6 < finrank k C) (upper : finrank k (range f) ≤ 6)
    (sep : ∀ u, (∀ i, g i u = 0) → u = 0)
    (symm : ∀ i j, finrank k (range (g i)) = finrank k (range (g j)))
    (read : ∀ i, ∃ q : range (g i) →ₗ[k] D, Function.Injective q) :
    ∀ i, finrank k (range (g i)) = 1 := by
  intro i
  obtain ⟨q,hq⟩ := read i
  have b := finrank_le_finrank_of_injective hq
  rw [line] at b
  by_contra e
  have zero : ∀ j, range (g j) = ⊥ := fun j => Submodule.finrank_eq_zero.mp (by rw [symm j i]; omega)
  have t := finrank_range_add_finrank_ker f
  have z : ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    suffices (⟨x,hx⟩ : ker f) = 0 from congrArg Subtype.val this
    apply sep
    intro j
    have gj := LinearMap.range_eq_bot.mp (zero j)
    rw [gj, LinearMap.zero_apply]
  rw [z, finrank_bot] at t
  omega

omit [FiniteDimensional k C] in
theorem dual_rank (f : C →ₗ[k] V) : finrank k (range f.dualMap) = finrank k (range f) := by
  have t := finrank_range_add_finrank_ker f.dualMap
  rw [ker_dualMap_eq_dualAnnihilator_range, Subspace.dual_finrank_eq] at t
  have u := Subspace.finrank_add_finrank_dualAnnihilator_eq (range f)
  omega

/-- Note 255 (1), for the linearized restriction, with geometric inputs explicit. -/
theorem restriction {E F : Fin m → End k V} (h : FlagPairs E F) (sq : ∀ i x, E i (E i x) = 0)
    (d : finrank k V = 8) (U : Submodule k V) (P : V →ₗ[k] Dual k V) (hp : Function.Injective P)
    (hz : ∀ x ∈ U, ∀ y ∈ U, P x y = 0) (kill : ∀ i, ∀ x ∈ U, E i x = 0)
    {S : Type*} [AddCommGroup S] [Module k S] [FiniteDimensional k S]
    (f : C →ₗ[k] S) (g : ι → ker f →ₗ[k] W) (mom : ι → W → Submodule k S)
    (dim : finrank k (range f) = 1 + m + finrank k U) (sep : ∀ u, (∀ i, g i u = 0) → u = 0)
    (inc : ∀ i u, mom i (g i u) ≤ range f)
    (lower : ∀ i u, g i u ≠ 0 → 6 ≤ finrank k (mom i (g i u))) :
    finrank k (range f) = min (finrank k C) 6 ∧
    finrank k (range f.dualMap) = min (finrank k C) 6 ∧
    (finrank k C ≤ 6 → Function.Injective f) ∧
    (6 ≤ finrank k C → m = 1 ∧ finrank k U = 4) := by
  obtain ⟨_,upper,eq⟩ := six h sq d U P hp hz kill
  have t := exact_rank f g mom (dim.le.trans upper) sep inc lower
  refine ⟨t, (dual_rank f).trans t, ?_, ?_⟩
  · intro b
    have a := finrank_range_add_finrank_ker f
    exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  · intro b
    exact eq.mp (dim.symm.trans (t.trans (min_eq_right b)))

end LieCharTwo.SpinRestriction
