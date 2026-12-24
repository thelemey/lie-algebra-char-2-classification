import LieCharTwo.Characters
import LieCharTwo.Engel

namespace LieCharTwo.Frame
open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a b c : Index 2}

def J (T : Frame k L 2) (a : Index 2) : Submodule k L := brackets (T.X a)

def Normal (T : Frame k L 2) (U : Submodule k L) :=
  U ≤ T.H ∧ ∀ t ∈ T.H, ∀ u ∈ U, ⁅t,u⁆ ∈ U

theorem normal (a : Index 2) : T.Normal (T.J a) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact T.same_mem_H hx hy
  · intro t ht u hu
    have g (v) (hv : v ∈ T.X a) : ⁅t,v⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) ht hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hu
      rw [leibniz_lie]; exact Submodule.add_mem _ (pair_mem (g _ hx) hy) (pair_mem hx (g _ hy))
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx

variable [LieAlgebra.IsSimple k L]

theorem split_H (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : T.H ≤ T.J a ⊔ T.J b := by
  intro t ht
  let W := T.X a ⊔ T.X b
  obtain ⟨P,fix,kill⟩ := T.selector 0
  have g : W ⊔ brackets W = ⊤ := T.two_generate ha hb hab
  have sum : ∀ i j : Index 2, i ≠ j → i+j ≠ 0 := by decide
  rw [← fix t ht]
  have mem : t ∈ W ⊔ brackets W := by rw [g]; trivial
  obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨u,hu,u',hu',rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add P,map_add P,kill a ha _ hu,kill b hb _ hu',zero_add,zero_add]
  clear mem ht
  induction hv using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hl
    obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_lie,lie_add,lie_add,map_add P,map_add P,map_add P,
      fix _ (T.same_mem_H hr hz),fix _ (T.same_mem_H hs hw),
      kill (a+b) (sum _ _ hab) _ (T.bracket_mem hr hw),kill (b+a) (sum _ _ hab.symm) _ (T.bracket_mem hs hz),
      zero_add,add_zero]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (pair_mem hr hz)) (Submodule.mem_sup_right (pair_mem hs hw))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem derived_le (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
    {t u} (ht : t ∈ T.H) (hu : u ∈ T.H) : ⁅t,u⁆ ∈ T.J a ⊔ (T.J b ⊓ T.J c) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp (split_H ha hb hab ht)
  obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp (split_H ha hc hac hu)
  rw [add_lie,lie_add q,swap_lie k p,swap_lie k q s]
  have na := T.normal a
  have nb := T.normal b
  have nc := T.normal c
  exact Submodule.add_mem _ (Submodule.mem_sup_left (na.2 _ hu _ hp)) (Submodule.add_mem _
    (Submodule.mem_sup_left (na.2 _ (nb.1 hq) _ hr)) (Submodule.mem_sup_right
      ⟨nb.2 _ (nc.1 hs) _ hq,by rw [swap_lie k]; exact nc.2 _ (nb.1 hq) _ hs⟩))

variable [FiniteDimensional k L] [IsAlgClosed k]

/-- The rank-one input is needed only in this weak form. -/
def SingularSections (T : Frame k L 2) : Prop :=
  ∀ a, a ≠ 0 → ∀ t ∈ T.J a, ∃ v ∈ T.X a, v ≠ 0 ∧ ⁅t,v⁆ = 0

/-- A nonzero eigenvalue somewhere in the nonzero part. -/
def Active (T : Frame k L 2) : Prop :=
  ∃ a, a ≠ 0 ∧ ∃ t ∈ T.H, ∃ v ∈ T.X a, v ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ ⁅t,v⁆ = c • v

omit [LieAlgebra.IsSimple k L] in
theorem nil_action (rank : HasRank k L 2) (ha : a ≠ 0) {t : L} (ht : t ∈ T.H)
    (h : ∃ v ∈ T.X a, v ≠ 0 ∧ ⁅t,v⁆ = 0) :
    IsNilpotent (T.move (a := 0) (b := a) ⟨t,ht⟩ (zero_add a)) := by
  obtain ⟨v,hv,hn,hz⟩ := h
  apply nil_of_spectrum
  intro x nx c hc
  exact single rank (ad_central ht) ha x.2 hv (fun he => nx (Subtype.ext he)) hn
    (show ad k L t x = c • x.val from congrArg Subtype.val hc)
    (show ad k L t v = (0 : k) • v by rw [ad_apply,hz,zero_smul])

theorem inter_singular (rank : HasRank k L 2) (sec : T.SingularSections)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) {t : L} (ht : t ∈ T.J b ⊓ T.J c) :
    ∃ v ∈ T.X (b+c), v ≠ 0 ∧ ⁅t,v⁆ = 0 := by
  have t0 := (T.normal b).1 ht.1
  let D (a : Index 2) := T.move (a := 0) (b := a) ⟨t,t0⟩ (zero_add a)
  have nil {a : Index 2} (ha : a ≠ 0) (g : t ∈ T.J a) : IsNilpotent (D a) :=
    nil_action rank ha t0 (sec a ha _ g)
  have ev {a : Index 2} (x : T.X a) : (D a x).val = ⁅t,x.val⁆ := ad_apply _ _
  obtain ⟨m,hm⟩ := nil hb ht.1
  obtain ⟨n,hn⟩ := nil hc ht.2
  by_contra! h
  have vanish (i j : ℕ) (x : T.X b) (hx : (D b ^ i) x = 0) (y : T.X c) (hy : (D c ^ j) y = 0) :
      ⁅x.val,y.val⁆ = 0 := by
    induction i generalizing x y j with
    | zero => rw [pow_zero] at hx; change x = 0 at hx; rw [hx]; simp
    | succ i ih =>
      induction j generalizing y with
      | zero => rw [pow_zero] at hy; change y = 0 at hy; rw [hy]; simp
      | succ j jh =>
        by_contra ne
        rw [pow_succ,mul_apply_eq_comp] at hx hy
        apply h _ (T.bracket_mem x.2 y.2) ne
        rw [leibniz_lie,← ev x,← ev y,jh _ hy]
        rw [ih (j+1) _ hx y (by rwa [pow_succ,mul_apply_eq_comp]),add_zero]
  have sum : b+c ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) b c hbc
  exact T.rank_two_support _ sum (bot_unique (mixed_span hb hc hbc ⊥ (fun x hx y hy =>
    vanish m n ⟨x,hx⟩ (by rw [hm]; rfl) ⟨y,hy⟩ (by rw [hn]; rfl))))

/-- The subspace of X_a annihilated by U. -/
def fixedPart (T : Frame k L 2) (a : Index 2) (U : Submodule k L) : Submodule k (T.X a) where
  carrier := {x | ∀ t ∈ U, ⁅t,x.val⁆ = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy t ht; simp [lie_add,hx t ht,hy t ht]
  smul_mem' := by intro s x hx t ht; simp [lie_smul,hx t ht]

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] in
theorem fixed_stable {U : Submodule k L} (hu : T.Normal U) (t : T.H) (x : T.X a)
    (hx : x ∈ T.fixedPart a U) : T.move (a := 0) t (zero_add a) x ∈ T.fixedPart a U := by
  intro u g
  change ⁅u,ad k L t x⁆ = 0
  rw [ad_apply,leibniz_lie,hx _ g,lie_zero,swap_lie k u,hx _ (hu.2 _ t.2 _ g),add_zero]

omit [LieAlgebra.IsSimple k L] in
theorem common_fixed (rank : HasRank k L 2) (ha : a ≠ 0) {U : Submodule k L} (hu : T.Normal U)
    (h : ∀ t ∈ U, ∃ v ∈ T.X a, v ≠ 0 ∧ ⁅t,v⁆ = 0) {P : Submodule k (T.X a)}
    (ne : P ≠ ⊥) (st : ∀ t : T.H, ∀ x ∈ P, T.move (a := 0) t (zero_add a) x ∈ P) :
    P ⊓ T.fixedPart a U ≠ ⊥ := by
  let N (u : U) := T.move (a := 0) (b := a) ⟨u,hu.1 u.2⟩ (zero_add a)
  have ev (u : U) (x : T.X a) : (N u x).val = ⁅u.val,x.val⁆ := ad_apply _ _
  have g : StrictFamily N := by
    apply engel_strict
    · exact ⟨0,by ext x; simp [ev]⟩
    · exact fun t u => ⟨t+u,by ext x; simp [ev,add_lie]⟩
    · exact fun r t => ⟨r • t,by ext x; simp [ev,smul_lie]⟩
    · intro t u
      refine ⟨⟨⁅t.val,u.val⁆, hu.2 _ (hu.1 t.2) _ u.2⟩,?_⟩
      ext x
      change (N _ x).val = (N t (N u x)).val - (N u (N t x)).val
      simp only [ev]; rw [leibniz_lie t.val u.val,add_sub_cancel_right]
    · exact fun t => nil_action rank ha (hu.1 t.2) (h _ t.2)
  obtain ⟨x,hx,nx,hg⟩ := g.step (P := P) (U := ⊥) (fun u => st ⟨u,hu.1 u.2⟩) (by simpa)
  intro eq
  apply nx
  rw [← eq]
  refine ⟨hx,fun t ht => ?_⟩
  exact (ev ⟨t,ht⟩ x).symm.trans (congrArg Subtype.val (show N ⟨t,ht⟩ x = 0 from hg _))

/-- Intersect the two common kernels. The commutator of H kills the result. -/
theorem root_line (rank : HasRank k L 2) (sec : T.SingularSections) (ha : a ≠ 0) :
    ∃ r : L →ₗ[k] k, (∃ x ∈ T.X a, x ≠ 0 ∧ ∀ t ∈ T.H, ⁅t,x⁆ = r t • x) ∧
      ∀ u ∈ T.X a, ∀ v ∈ T.X a, r ⁅u,v⁆ = 0 := by
  obtain ⟨b,hb,hba⟩ : ∃ b : Index 2, b ≠ 0 ∧ b ≠ a := by
    by_cases h : a = 1
    · subst a; exact ⟨![0,1],by decide⟩
    · exact ⟨1,one_ne_zero,Ne.symm h⟩
  let c := b+a
  have hc : c ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) _ _ hba
  have hbc : b ≠ c := by simp [c,ha]
  have hac : a ≠ c := by simp [c,hb]
  have e : b+c = a := (by decide : ∀ i j : Index 2, i+(i+j)=j) _ _
  let K := T.J b ⊓ T.J c
  have nk : T.Normal K := ⟨inf_le_left.trans (T.normal b).1,fun t ht u hu =>
    ⟨(T.normal b).2 _ ht _ hu.1,(T.normal c).2 _ ht _ hu.2⟩⟩
  have sk (t) (ht : t ∈ K) : ∃ v ∈ T.X a, v ≠ 0 ∧ ⁅t,v⁆ = 0 :=
    e ▸ inter_singular rank sec hb hc hbc ht
  have : Nontrivial (T.X a) := Submodule.nontrivial_iff_ne_bot.mpr (T.rank_two_support a ha)
  have ne : T.fixedPart a (T.J a) ≠ ⊥ := by
    simpa using common_fixed rank ha (T.normal a) (sec a ha) (P := ⊤) top_ne_bot (by simp)
  let U := T.fixedPart a (T.J a) ⊓ T.fixedPart a K
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr
    (common_fixed rank ha nk sk ne (fixed_stable (T.normal a)))
  let F (t : T.H) : End k U := (T.move (a := 0) t (zero_add a)).restrict (p := U) (q := U)
    (fun x hx => ⟨fixed_stable (T.normal a) t x hx.1,fixed_stable nk t x hx.2⟩)
  have act (t : T.H) (x : U) : (F t x).val.val = ⁅t.val,x.val.val⁆ := ad_apply _ _
  have com (t u : T.H) (x : U) : F t (F u x) = F u (F t x) := by
    have g : ⁅⁅t.val,u.val⁆,x.val.val⁆ = 0 := by
      obtain ⟨p,hp,q,hq,pq⟩ := Submodule.mem_sup.mp (derived_le ha hb hc hba.symm hac t.2 u.2)
      rw [← pq,add_lie,x.2.1 _ hp,x.2.2 _ hq,add_zero]
    apply Subtype.ext; apply Subtype.ext
    rw [act,act,act,act,leibniz_lie,g,zero_add]
  obtain ⟨x,nx,ev⟩ := common_vector F com
  let w := x.val.val
  have nw : w ≠ 0 := fun h => nx (Subtype.ext (Subtype.ext h))
  obtain ⟨l,hl⟩ : ∃ l : L →ₗ[k] k, l w = 1 := by
    let B := Basis.ofVectorSpace k L
    obtain ⟨i,hi⟩ : ∃ i, B.coord i w ≠ 0 := by
      by_contra! h
      apply nw; apply B.repr.injective; ext i; simpa using h i
    exact ⟨(B.coord i w)⁻¹ • B.coord i, by simp only [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hi]⟩
  let r := l.comp (ad k L w).toLinearMap
  have eq (t : L) : r t = l ⁅t,w⁆ := by
    change l (ad k L w t) = _
    rw [ad_apply,swap_lie k]
  refine ⟨r,⟨w,x.val.2,nw,?_⟩,?_⟩
  · intro t ht
    obtain ⟨s,hs⟩ := ev ⟨t,ht⟩
    have g : ⁅t,w⁆ = s • w := (act ⟨t,ht⟩ x).symm.trans
      (congrArg (fun y : U => y.val.val) hs)
    rw [eq,g,map_smul,hl,smul_eq_mul,mul_one]
  · intro u hu v hv
    rw [eq,x.2.1 _ (pair_mem hu hv),map_zero]

/-- The two remaining structural inputs to the numerical part of Note 22. -/
theorem characters_of_sections (rank : HasRank k L 2) (sec : T.SingularSections) (act : T.Active) :
    Nonempty T.Characters := by
  classical
  choose r line own using fun a ha => root_line rank sec (a := a) ha
  let R (a : Index 2) := if ha : a ≠ 0 then r a ha else 0
  refine ⟨⟨R,?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨x,hx,nx,g⟩ := line a ha
    rw [show R a = r a ha by simp [R,ha]]
    exact strict_of_line rank ha _ hx nx g
  · intro a ha; rw [show R a = r a ha by simp [R,ha]]; exact own a ha
  · obtain ⟨a,ha,t,ht,v,hv,nv,c,nc,ev⟩ := act
    obtain ⟨x,hx,nx,g⟩ := line a ha
    have eq := single rank (ad_central ht) ha hx hv nx nv
      (show ad k L t x = r a ha t • x by rw [ad_apply,g _ ht])
      (show ad k L t v = c • v by rw [ad_apply,ev])
    exact ⟨a,ha,t,ht,by simpa [R,ha,eq] using nc⟩

end LieCharTwo.Frame
