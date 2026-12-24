import LieCharTwo.LocalTwo

namespace LieCharTwo.Frame
open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a b : Index 2}

/-- If every homogeneous square kills v, the envelope moves v only along [L,v]. -/
theorem orbit_inner {v : L} (kill : ∀ b, ∀ x ∈ T.X b, ⁅x,⁅x,v⁆⁆ = 0)
    {D : LieDerivation k L L} (hD : D ∈ envelope k L) : ∃ t : L, D v = ⁅t,v⁆ := by
  have sq (x : L) : ∃ y : L, ⁅x,⁅x,v⁆⁆ = ⁅y,v⁆ := by
    have hx : x ∈ ⨆ b, T.X b := by rw [T.span_weights]; trivial
    refine Submodule.iSup_induction T.X (motive := fun z => ∃ y : L, ⁅z,⁅z,v⁆⁆ = ⁅y,v⁆)
      hx (fun b z hz => ⟨0, by rw [kill b z hz,zero_lie]⟩) ⟨0,by simp⟩ ?_
    rintro u w ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s + ⁅u,w⁆ + t,?_⟩
    rw [add_lie,add_lie,lie_add,lie_add,hs,ht,leibniz_lie u w v,add_lie,add_lie]
    rw [add_assoc,add_assoc ⁅⁅u,w⁆,v⁆, ← add_assoc ⁅w,⁅u,v⁆⁆,double_zero k,zero_add,add_assoc]
  change Generated D at hD
  induction hD with
  | base x => exact ⟨x,ad_apply _ _⟩
  | add _ _ h g =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := g
    exact ⟨x+y,by rw [LieDerivation.add_apply,hx,hy,add_lie]⟩
  | smul r _ h =>
    obtain ⟨x,hx⟩ := h
    exact ⟨r • x,by rw [LieDerivation.smul_apply,hx,smul_lie]⟩
  | @bracket D B h _ _ _ =>
    obtain ⟨x,e⟩ := envelope_bracket_inner h B
    exact ⟨x,by rw [← e,ad_apply]⟩
  | @sq D _ h =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := sq x
    exact ⟨y + D x,by rw [square_apply,hx,D.apply_lie_eq_add,hx,hy,add_lie]⟩

/-- A nonzero weight vector fixed by H detects a nonzero homogeneous square. -/
theorem square_detects (ha : a ≠ 0) {v : L} (hv : v ∈ T.X a) (nv : v ≠ 0)
    (fix : ∀ t ∈ T.H, ⁅t,v⁆ = 0) : ∃ b, ∃ x ∈ T.X b, ⁅x,⁅x,v⁆⁆ ≠ 0 := by
  by_contra! no
  obtain ⟨i,hi⟩ : ∃ i, a i = 1 := by
    by_contra! h
    exact ha (funext fun i => (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ (h i))
  obtain ⟨x,hx⟩ := orbit_inner (T := T) no (T.inside i)
  rw [show T.op i v = scalar k (a i) • v from hv i,hi,map_one,one_smul] at hx
  obtain ⟨P,idP,killP⟩ := T.selector a
  apply nv
  rw [← idP v hv,hx]
  have g : ∀ y : L, P ⁅y,v⁆ = 0 := by
    intro y
    have hy : y ∈ ⨆ b, T.X b := by rw [T.span_weights]; trivial
    refine Submodule.iSup_induction T.X (motive := fun z => P ⁅z,v⁆ = 0) hy ?_ (by simp) ?_
    · intro b z hz
      by_cases h : b = 0
      · subst b; rw [fix z hz,map_zero]
      · exact killP (b+a) (by simp [h]) _ (T.bracket_mem hz hv)
    · intro z w hz hw; rw [add_lie,map_add,hz,hw,add_zero]
  exact g x

variable [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- The centralizer acts commutatively on the common H-kernel in X_a. -/
theorem central_line (rank : HasRank k L 2) (ha : a ≠ 0) (inactive : ¬T.Active) :
    ∃ v ∈ T.X a, v ≠ 0 ∧ (∀ t ∈ T.H, ⁅t,v⁆ = 0) ∧ ∀ D ∈ T.C, ∃ s : k, D v = s • v := by
  have : Nontrivial (T.X a) := Submodule.nontrivial_iff_ne_bot.mpr (T.rank_two_support a ha)
  have ker (t : L) (ht : t ∈ T.H) : ∃ v ∈ T.X a, v ≠ 0 ∧ ⁅t,v⁆ = 0 := by
    obtain ⟨s,hs⟩ := End.exists_eigenvalue (T.move (a := 0) ⟨t,ht⟩ (zero_add a))
    obtain ⟨x,hx⟩ := hs.exists_hasEigenvector
    have e : ad k L t x = s • x.val := congrArg Subtype.val hx.apply_eq_smul
    rw [ad_apply] at e
    have ne : x.val ≠ 0 := fun g => hx.2 (Subtype.ext g)
    have z : s = 0 := Classical.byContradiction fun h => inactive ⟨a,ha,t,ht,x,x.2,ne,s,h,e⟩
    exact ⟨x,x.2,ne,by rw [e,z,zero_smul]⟩
  let U := T.fixedPart a T.H
  have nH : T.Normal T.H := ⟨le_rfl,fun _ hx _ hy => T.same_mem_H (a := 0) hx hy⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr (by
    simpa [U] using common_fixed rank ha nH ker (P := ⊤) top_ne_bot (fun _ _ _ => trivial))
  have st (D : T.C) {b} {x} (hx : x ∈ T.X b) : D.val x ∈ T.X b := by
    intro j
    have e := DFunLike.congr_fun (D.2.2 j) x
    rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at e
    rw [sub_eq_zero.mp e,hx j,map_smul]
  let A (D : T.C) : End k (T.X a) := D.val.toLinearMap.restrict (fun _ h => st D h)
  have stable (D : T.C) : ∀ x ∈ U, A D x ∈ U := by
    intro x hx t ht
    have e := D.val.apply_lie_eq_add t x.val
    rw [hx _ ht,map_zero,hx _ (st D (b := 0) ht),add_zero] at e
    exact e.symm
  let F (D : T.C) : End k U := (A D).restrict (stable D)
  have comm (D B : T.C) (x : U) : F D (F B x) = F B (F D x) := by
    obtain ⟨t,ht⟩ := envelope_bracket_inner D.2.1 B.val
    have t0 : t ∈ T.H := by
      intro i
      simp only [Pi.zero_apply,map_zero,zero_smul]
      apply simple_ad_injective (k := k)
      rw [← bracket_ad,ht,map_zero,leibniz_lie,D.2.2 i,B.2.2 i,lie_zero,zero_lie,add_zero]
    apply Subtype.ext; apply Subtype.ext
    apply sub_eq_zero.mp
    change ⁅D.val,B.val⁆ x.val.val = 0
    rw [← ht,ad_apply]; exact x.2 _ t0
  obtain ⟨x,hx,he⟩ := common_vector F comm
  refine ⟨x.val,x.val.2,fun e => hx (Subtype.ext (Subtype.ext e)),x.2,?_⟩
  intro D hD
  obtain ⟨s,hs⟩ := he ⟨D,hD⟩
  exact ⟨s,congrArg (fun z : U => z.val.val) hs⟩

omit [LieAlgebra.IsSimple k L] in
/-- A nonzero eigenvalue of a homogeneous square forces matching dimensions. -/
theorem square_match (rank : HasRank k L 2) (ha : a ≠ 0) {v x : L}
    (hv : v ∈ T.X a) (nv : v ≠ 0) (hx : x ∈ T.X b) {s : k} (ns : s ≠ 0)
    (ev : ⁅x,⁅x,v⁆⁆ = s • v) : b+a ≠ 0 ∧ T.mult a = T.mult (b+a) := by
  let D := square (ad k L x)
  have cen : D ∈ T.C := ⟨square_mem (ad_mem x),fun i => by
    rw [← lie_skew,show ⁅D,T.op i⁆ = 0 from square_ad_centralizes hx i,neg_zero]⟩
  have inj {c d : Index 2} (hc : c ≠ 0) (e : b+c=d) {u : L}
      (hu : u ∈ T.X c) (nu : u ≠ 0) (eq : ⁅x,⁅x,u⁆⁆ = s • u) : T.mult c ≤ T.mult d := by
    apply LinearMap.finrank_le_finrank_of_injective (f := T.move ⟨x,hx⟩ e)
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra ne
    have g : ad k L x w = 0 := congrArg Subtype.val hw
    apply ns
    exact single rank cen hc hu w.2 nu (fun h => ne (Subtype.ext h))
      (by simp only [D,square_apply,ad_apply,eq])
      (show D w = (0 : k) • w.val by rw [show D w = ad k L x (ad k L x w) from rfl,g,map_zero,zero_smul])
  have nx : x ≠ 0 := by
    intro g; rw [g,zero_lie] at ev; exact (smul_ne_zero ns nv) ev.symm
  have ba : b+a ≠ 0 := by
    intro he
    have h : b = a := (by decide : ∀ i j : Index 2, i+j=0 → i=j) _ _ he
    subst b
    exact ns (single rank cen ha hv hx nv nx (by simp only [D,square_apply,ad_apply,ev])
      (show D x = (0 : k) • x by simp [D]))
  have nz : ⁅x,v⁆ ≠ 0 := by
    intro g; rw [g,lie_zero] at ev; exact (smul_ne_zero ns nv) ev.symm
  exact ⟨ba,le_antisymm (inj ha rfl hv nv ev) (inj ba
    ((by decide : ∀ i j : Index 2, i+(i+j)=j) _ _) (T.bracket_mem hx hv) nz
    (by rw [ev,lie_smul]))⟩

/-- When H has no nonzero eigenvalue, every root has a different partner
of the same multiplicity. No rank-one solvability theorem is needed. -/
theorem inactive_partner (rank : HasRank k L 2) (inactive : ¬T.Active) (ha : a ≠ 0) :
    ∃ c, c ≠ 0 ∧ c ≠ a ∧ T.mult a = T.mult c := by
  obtain ⟨v,hv,nv,fix,ev⟩ := central_line rank ha inactive
  obtain ⟨b,x,hx,ne⟩ := square_detects ha hv nv fix
  have hb : b ≠ 0 := by intro e; subst b; exact ne (by rw [fix x hx,lie_zero])
  obtain ⟨s,hs⟩ := ev (square (ad k L x)) ⟨square_mem (ad_mem x),fun i => by
    rw [← lie_skew,square_ad_centralizes hx i,neg_zero]⟩
  simp only [square_apply,ad_apply] at hs
  have ns : s ≠ 0 := by intro h; rw [h,zero_smul] at hs; exact ne hs
  obtain ⟨h,g⟩ := square_match rank ha hv nv hx ns hs
  exact ⟨b+a,h,by simp [hb],g⟩

/-- The nonzero weights form a three-element set, so partners imply uniformity. -/
theorem uniform_inactive (rank : HasRank k L 2) (inactive : ¬T.Active) : T.Uniform := by
  intro i j hi hj _ _
  by_cases e : i = j
  · rw [e]
  obtain ⟨u,hu,ni,eu⟩ := inactive_partner rank inactive hi
  obtain ⟨v,hv,nj,ev⟩ := inactive_partner rank inactive hj
  by_cases a : u = j
  · rwa [a] at eu
  by_cases b : v = i
  · rw [ev,b]
  have third : ∀ i j u : Index 2, i ≠ 0 → j ≠ 0 → i ≠ j → u ≠ 0 → u ≠ i → u ≠ j →
      u = i+j := by decide
  rw [eu,ev,third i j u hi hj e hu ni a,third i j v hi hj e hv b nj]

/-- Only the active branch needs the rank-one input for equal multiplicity. -/
theorem uniform_of_sections (rank : HasRank k L 2) (sec : T.Active → T.SingularSections) :
    T.Uniform := by
  by_cases act : T.Active
  · exact (numeric_active rank (sec act) act).1
  · exact uniform_inactive rank act

end LieCharTwo.Frame
