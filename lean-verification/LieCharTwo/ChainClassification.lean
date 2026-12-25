import LieCharTwo.FrobeniusChains

namespace LieCharTwo.Chains
open Module LinearMap Submodule
variable {k C Q : Type*} [Field k] [AddCommGroup C] [Module k C]
  [AddCommGroup Q] [Module k Q] {σ : k →+* k} [RingHomSurjective σ]

variable {p : C →ₗ[k] Q} {F : C →ₛₗ[σ] Q} {n : ℕ}
  {D R : Type*} [AddCommGroup D] [Module k D] [AddCommGroup R] [Module k R]
  {q : D →ₗ[k] R} {G : D →ₛₗ[σ] R} {x : ℕ → ℕ → C} {y : ℕ → ℕ → D}

/-- Isomorphism of the two arrows, including the induced map of quotients. -/
def Iso (p : C →ₗ[k] Q) (F : C →ₛₗ[σ] Q) (q : D →ₗ[k] R) (G : D →ₛₗ[σ] R) :=
  ∃ (e : C ≃ₗ[k] D) (t : Q ≃ₗ[k] R), (∀ z, t (p z) = q (e z)) ∧ ∀ z, t (F z) = G (e z)

theorem preserve (h : Iso p F q G) : width p F = width q G := by
  obtain ⟨e,t,a,b⟩ := h
  have sub (j) : (level p F j).map e.toLinearMap = level q G j := by
    induction j with
    | zero => simp [level]
    | succ j ih =>
      ext z
      obtain ⟨u,rfl⟩ := e.surjective z
      have m (S : Submodule k C) : e u ∈ S.map e.toLinearMap ↔ u ∈ S := by
        constructor
        · rintro ⟨x,hx,r⟩; exact (e.injective r) ▸ hx
        exact fun hu => ⟨u,hu,rfl⟩
      rw [m,level,level,← ih,mem_comap,mem_comap,← a]
      constructor
      · rintro ⟨w,hw,r⟩; exact ⟨e w,⟨w,hw,rfl⟩,by rw [← b,r]⟩
      · rintro ⟨_,⟨w,hw,rfl⟩,r⟩; exact ⟨w,hw,t.injective ((b w).trans r)⟩
  funext j
  rw [width,width,← sub,← sub j,← (e.submoduleMap _).finrank_eq,← (e.submoduleMap _).finrank_eq]

theorem carry (h : ∀ j, Row p F x j) (g : ∀ j, Row q G y j) (e : C ≃ₗ[k] D)
    (a : ∀ j i, e (x j i) = y j i) : ker p ≤ ker (q.comp e.toLinearMap) := by
  rw [← starts p F]
  apply generated h
  intro j hj i hi
  have z : j = 0 := by omega
  subst j
  change q (e (x 0 i)) = 0
  rw [a,← mem_ker,← starts q G,← (g 0).2.2.1]
  by_cases r : i < width q G 0
  · exact (inside ..).2 i r
  rw [(g 0).2.2.2.1 i (by omega)]; exact zero_mem _

theorem descend (hp : Function.Surjective p) (hq : Function.Surjective q) (e : C ≃ₗ[k] D)
    (a : ker p ≤ ker (q.comp e.toLinearMap)) (b : ker q ≤ ker (p.comp e.symm.toLinearMap)) :
    ∃ t : Q ≃ₗ[k] R, ∀ z, t (p z) = q (e z) := by
  obtain ⟨t,ht⟩ := (LinearMap.liftOfSurjective (M₃:=R) hp).symm.surjective ⟨_,a⟩
  have t0 (z) : t (p z) = q (e z) := LinearMap.congr_fun (congrArg Subtype.val ht) z
  have inj : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    intro x h
    obtain ⟨z,rfl⟩ := hp x
    rw [t0] at h
    have g : p (e.symm (e z)) = 0 := b (show e z ∈ ker q from h)
    simpa using g
  have sur : Function.Surjective t := by
    intro y; obtain ⟨w,rfl⟩ := hq y; obtain ⟨z,rfl⟩ := e.surjective w
    exact ⟨_,t0 z⟩
  exact ⟨LinearEquiv.ofBijective t ⟨inj,sur⟩,t0⟩

variable [FiniteDimensional k C] [FiniteDimensional k D] {m : ℕ}

theorem iso_iff_width (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hn : level p F n = ⊤) (hm : level q G m = ⊤) : Iso p F q G ↔ width p F = width q G := by
  refine ⟨preserve,fun r => ?_⟩
  obtain ⟨x,h⟩ := chains hp hn
  obtain ⟨y,g⟩ := chains hq hm
  obtain ⟨b,hb⟩ := array_basis h (exhausted hn (le_max_left n m)) r
  obtain ⟨c,hc⟩ := array_basis g (exhausted hm (le_max_right n m)) rfl
  let e := b.equiv c (Equiv.refl _)
  have a (j i) : e (x j i) = y j i := by
    by_cases hi : i < width q G j
    · have lt : j < max n m := by
        by_contra! u
        rw [zero_width hm ((le_max_right n m).trans u)] at hi; omega
      let z : Node (width q G) (max n m) := ⟨⟨j,lt⟩,⟨i,hi⟩⟩
      exact (congrArg e (hb z).symm).trans ((b.equiv_apply z c (Equiv.refl _)).trans (hc z))
    rw [(h j).2.2.2.1 i (by rw [r]; omega),(g j).2.2.2.1 i (by omega),map_zero]
  obtain ⟨t,t0⟩ := descend hp hq e (carry h g e a)
    (carry g h e.symm (fun j i => by rw [← a,e.symm_apply_apply]))
  refine ⟨e,t,t0,?_⟩
  have eq : t.toLinearMap.comp F = G.comp e.toLinearMap := by
    apply b.ext; intro z
    change t (F (b z)) = G (e (b z))
    rw [hb,a,(h _).2.2.2.2,t0,a,(g _).2.2.2.2]
  exact fun z => LinearMap.congr_fun eq z

/-- Length of the i-th chain (indices start at zero). -/
noncomputable def lengths (d : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, d j ≤ i then Nat.find h else 0

theorem cell (hp : Function.Surjective p) (hn : level p F n = ⊤) (j i : ℕ) :
    j < lengths (width p F) i ↔ i < width p F j := by
  classical
  have t : ∃ a, width p F a ≤ i := ⟨n,by rw [zero_width hn le_rfl]; omega⟩
  obtain ⟨x,h⟩ := chains hp hn
  have anti : Antitone (width p F) := antitone_nat_of_succ_le fun a => (h a).1
  rw [lengths,dite_eq_left t]
  exact ⟨fun l => lt_of_not_ge (Nat.find_min t l),fun r => lt_of_not_ge fun a =>
    (not_lt_of_ge ((anti a).trans (Nat.find_spec t))) r⟩

theorem classify (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hn : level p F n = ⊤) (hm : level q G m = ⊤) :
    Iso p F q G ↔ lengths (width p F) = lengths (width q G) := by
  rw [iso_iff_width hp hq hn hm]
  refine ⟨congrArg lengths,fun r => ?_⟩
  funext j
  have t (i) : i < width p F j ↔ i < width q G j := by
    rw [← cell hp hn,← cell hq hm,r]
  exact le_antisymm (not_lt.mp fun l => (lt_irrefl _) ((t _).mp l))
    (not_lt.mp fun l => (lt_irrefl _) ((t _).mpr l))

theorem partition (hp : Function.Surjective p) (hn : level p F n = ⊤) :
    Antitone (lengths (width p F)) ∧ (∀ i, 0 < lengths (width p F) i ↔ i < finrank k (ker p)) ∧
    ∀ i, lengths (width p F) i ≤ n := by
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · intro a b h
    by_contra! r
    have g := (cell hp hn _ _).mp r
    exact (lt_irrefl _) ((cell hp hn _ _).mpr (lt_of_le_of_lt h g))
  · rw [cell hp hn,width,starts,level,finrank_bot,Nat.sub_zero]
  · by_contra! r
    have g := (cell hp hn _ _).mp r
    rw [zero_width hn le_rfl] at g; omega

theorem count_min (a b : ℕ) :
    (∑ i ∈ Finset.range a, if i < b then 1 else 0) = min a b := by
  rw [Finset.sum_boole,show (Finset.range a).filter (· < b) = Finset.range (min a b) by
    ext i; simp [lt_min_iff],Finset.card_range,Nat.cast_id]

theorem dimension (hp : Function.Surjective p) (hn : level p F n = ⊤) (j : ℕ) :
    finrank k (level p F j) = ∑ i ∈ Finset.range (finrank k (ker p)), min j (lengths (width p F) i) := by
  rw [← size]
  simp_rw [← count_min]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [cell hp hn,count_min]
  exact (min_eq_right (show width p F a ≤ finrank k (ker p) by
    by_contra! r
    have u := (cell hp hn _ _).mpr r
    exact (lt_irrefl _) (((partition hp hn).2.1 _).mp (Nat.zero_lt_of_lt u)))).symm

theorem sum_lengths (hp : Function.Surjective p) (hn : level p F n = ⊤) :
    (∑ i ∈ Finset.range (finrank k (ker p)), lengths (width p F) i) = finrank k C := by
  have h := dimension hp hn n
  rw [hn,finrank_top] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => (min_eq_right ((partition hp hn).2.2 i)).symm

scoped instance squareSurj [CharP k 2] [PerfectRing k 2] : RingHomSurjective (frobenius k 2) :=
  ⟨(frobeniusEquiv k 2).surjective⟩

/-- Specialization of (2) to the quotient by N and the square Frobenius. -/
theorem normal [CharP k 2] [PerfectRing k 2] (N : Submodule k C)
    (ψ : C →ₛₗ[frobenius k 2] (C ⧸ N)) (hn : level N.mkQ ψ n = ⊤) :
    ∃ (x : ℕ → ℕ → C) (b : Basis (Node (width N.mkQ ψ) n) k C),
      (∀ a, b a = x a.1 a.2) ∧ N = span k (Set.range (x 0)) ∧
      (∀ j i, ψ (x j i) = N.mkQ (x (j+1) i)) ∧
      ∀ j i, lengths (width N.mkQ ψ) i ≤ j → x j i = 0 := by
  have hp := N.mkQ_surjective
  obtain ⟨x,h⟩ := chains hp hn
  obtain ⟨b,hb⟩ := array_basis h hn rfl
  refine ⟨x,b,hb,?_,fun j => (h j).2.2.2.2,fun j i l =>
    (h j).2.2.2.1 i (not_lt.mp fun r => (not_lt_of_ge l) ((cell hp hn j i).mpr r))⟩
  have t : level N.mkQ ψ 1 = N := by rw [starts,ker_mkQ]
  rw [← t]; apply le_antisymm
  · apply generated h; intro j hj i _
    have z : j = 0 := by omega
    subst j; exact subset_span ⟨i,rfl⟩
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← (h 0).2.2.1]
    by_cases q : i < width N.mkQ ψ 0
    · exact (inside ..).2 i q
    rw [(h 0).2.2.2.1 i (by omega)]; exact zero_mem _

omit [FiniteDimensional k C] in
theorem iterate (N : Submodule k C) (A : C →ₛₗ[σ] C) (j : ℕ) :
    level N.mkQ (N.mkQ.comp A) (j+1) = N ⊔ (level N.mkQ (N.mkQ.comp A) j).map A := by
  rw [level,Submodule.map_comp,comap_map_eq,ker_mkQ,sup_comm]

end LieCharTwo.Chains
