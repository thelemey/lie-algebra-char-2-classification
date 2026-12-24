import LieCharTwo.Radical

namespace LieCharTwo.Frame
open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a b : Index 2}

/-- Scalar parts of the zero-weight actions. The values off H are arbitrary
linear extensions. No root forms or equalities between dimensions are assumed. -/
structure Characters (T : Frame k L 2) where
  r : Index 2 → L →ₗ[k] k
  strict : ∀ a, a ≠ 0 → StrictFamily (T.adjust a (r a))
  own : ∀ a, a ≠ 0 → ∀ x ∈ T.X a, ∀ y ∈ T.X a, r a ⁅x,y⁆ = 0
  active : ∃ a, a ≠ 0 ∧ ∃ t ∈ T.H, r a t ≠ 0

namespace Characters
variable (C : Characters T)

theorem unique (ha : a ≠ 0) (t : T.H) {v : L} (hv : v ∈ T.X a) (hn : v ≠ 0)
    {c : k} (h : ⁅t.val,v⁆ = c • v) : C.r a t = c := by
  obtain ⟨S,hs,⟨n,ht⟩,lower⟩ := C.strict a ha
  by_contra ne
  let w : T.X a := ⟨v,hv⟩
  have step (i : ℕ) (g : w ∈ S i) : v = 0 := by
    induction i with
    | zero => rw [hs] at g; exact congrArg Subtype.val (show w = 0 from g)
    | succ i ih =>
      apply ih
      have q := lower i t w g
      have e : T.adjust a (C.r a) t w = (c - C.r a t) • w := by
        apply Subtype.ext
        change ad k L t v - C.r a t • v = (c - C.r a t) • v
        rw [ad_apply,h,sub_smul]
      rw [e] at q
      simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ne))] using
        (S i).smul_mem (c - C.r a t)⁻¹ q
  exact hn (step n (by rw [ht]; trivial))

variable [LieAlgebra.IsSimple k L]

theorem common (ha : a ≠ 0) : ∃ x ∈ T.X a, x ≠ 0 ∧ ∀ t : T.H, ⁅t.val,x⁆ = C.r a t • x := by
  have : Nontrivial (T.X a) := Submodule.nontrivial_iff_ne_bot.mpr (T.rank_two_support a ha)
  obtain ⟨x,_,hx,h⟩ := (C.strict a ha).step (P := ⊤) (U := ⊥) (by simp) (by simp)
  refine ⟨x,x.2,fun e => hx (show x = 0 from Subtype.ext e),fun t => ?_⟩
  have g : ad k L t x - C.r a t • x.val = 0 := congrArg Subtype.val (show T.adjust a (C.r a) t x = 0 from h t)
  rw [ad_apply] at g
  exact sub_eq_zero.mp g

theorem derived (ha : a ≠ 0) (t : L) (ht : t ∈ T.H) (u : L) (hu : u ∈ T.H) : C.r a ⁅t,u⁆ = 0 := by
  obtain ⟨v,hv,hn,g⟩ := C.common ha
  have h (x : L) (hx : x ∈ T.H) : ⁅x,v⁆ = C.r a x • v := g ⟨x,hx⟩
  refine C.unique ha ⟨⁅t,u⁆,T.same_mem_H (a := 0) ht hu⟩ hv hn ?_
  change ⁅⁅t,u⁆,v⁆ = (0 : k) • v
  rw [twice_lie k,h t ht,h u hu,lie_smul,lie_smul,h t ht,h u hu,smul_comm,double_zero k,zero_smul]

/-- Select the first pair of filtration levels giving a nonzero bracket. -/
theorem add (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (t : T.H) :
    C.r (a+b) t = C.r a t + C.r b t := by
  have hc : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) _ _ hab
  obtain ⟨S,hs,⟨m,hm⟩,ls⟩ := C.strict a ha
  obtain ⟨P,hp,⟨n,hn⟩,lp⟩ := C.strict b hb
  by_contra ne
  have vanish (i j : ℕ) (x : T.X a) (hx : x ∈ S i) (y : T.X b) (hy : y ∈ P j) : ⁅x.val,y.val⁆ = 0 := by
    induction i generalizing x y j with
    | zero => rw [hs] at hx; rw [show x = 0 from hx]; simp
    | succ i ih =>
      induction j generalizing y with
      | zero => rw [hp] at hy; rw [show y = 0 from hy]; simp
      | succ j jh =>
        by_contra h
        apply ne
        apply C.unique hc t (T.bracket_mem x.2 y.2) h
        have g := ih (j+1) _ (ls i t x hx) _ hy
        have f := jh _ (lp j t y hy)
        change ⁅ad k L t x - C.r a t • x.val,y.val⁆ = 0 at g
        change ⁅x.val,ad k L t y - C.r b t • y.val⁆ = 0 at f
        rw [ad_apply,sub_lie,smul_lie] at g
        rw [ad_apply,lie_sub,lie_smul] at f
        rw [leibniz_lie, sub_eq_zero.mp g,sub_eq_zero.mp f,add_smul]
  apply T.rank_two_support _ hc
  exact bot_unique (mixed_span ha hb hab ⊥ (fun x hx y hy =>
    vanish m n ⟨x,hx⟩ (by rw [hm]; trivial) ⟨y,hy⟩ (by rw [hn]; trivial)))

def component (i : Fin 2) (j : Index 2) : LinearMap.BilinForm k L :=
  LinearMap.mk₂ k (fun x y => C.r j ⁅T.op i x,T.op i y⁆)
    (by intros; simp only [map_add,add_lie]) (by intros; simp only [map_smul,smul_lie])
    (by intros; simp only [map_add,lie_add]) (by intros; simp only [map_smul,lie_smul])

def B : LinearMap.BilinForm k L := C.component 0 ![0,1] + C.component 1 ![1,1]

theorem eval (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (x) (hx : x ∈ T.X b) (y) (hy : y ∈ T.X b) :
    C.r a ⁅x,y⁆ = C.B x y := by
  have other {j : Index 2} (hj : j ≠ 0) (hjb : j ≠ b) : C.r a ⁅x,y⁆ = C.r j ⁅x,y⁆ := by
    by_cases h : a = j
    · rw [h]
    have e : j = a+b := by
      have g : ∀ p q s : Index 2, p ≠ 0 → q ≠ 0 → p ≠ q → s ≠ 0 → s ≠ q → p ≠ s → s=p+q := by decide
      exact g a b j ha hb hab hj hjb h
    rw [e]
    have g : C.r (a+b) ⁅x,y⁆ = C.r a ⁅x,y⁆ + C.r b ⁅x,y⁆ := C.add ha hb hab ⟨_,T.same_mem_H hx hy⟩
    rw [g,C.own b hb _ hx _ hy,add_zero]
  change _ = C.r ![0,1] ⁅T.op 0 x,T.op 0 y⁆ + C.r ![1,1] ⁅T.op 1 x,T.op 1 y⁆
  rw [hx 0,hy 0,hx 1,hy 1]
  have cases : ∀ i : Index 2, i ≠ 0 → i = ![1,0] ∨ i = ![0,1] ∨ i = ![1,1] := by decide
  rcases cases b hb with rfl | rfl | rfl
  · simpa using other (j := ![0,1]) (by decide) (by decide)
  · simpa using other (j := ![1,1]) (by decide) (by decide)
  · simpa [C.own _ hb _ hx _ hy] using other (j := ![0,1]) (by decide) (by decide)

omit [LieAlgebra.IsSimple k L] in
theorem sym (x y : L) : C.B x y = C.B y x := by
  change C.r ![0,1] ⁅T.op 0 x,T.op 0 y⁆ + C.r ![1,1] ⁅T.op 1 x,T.op 1 y⁆ =
    C.r ![0,1] ⁅T.op 0 y,T.op 0 x⁆ + C.r ![1,1] ⁅T.op 1 y,T.op 1 x⁆
  rw [swap_lie k (T.op 0 x),swap_lie k (T.op 1 x)]

theorem inv (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (x) (hx : x ∈ T.X a)
    (v) (hv : v ∈ T.X b) (w) (hw : w ∈ T.X (a+b)) : C.B ⁅x,v⁆ w = C.B v ⁅x,w⁆ := by
  have hz : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) _ _ hab
  have hw' : ⁅x,w⁆ ∈ T.X b := (by decide : ∀ i j : Index 2, i+(i+j)=j) a b ▸ T.bracket_mem hx hw
  have hv' : ⁅v,w⁆ ∈ T.X a := (by decide : ∀ i j : Index 2, j+(i+j)=i) a b ▸ T.bracket_mem hv hw
  rw [← C.eval ha hz (by simpa) _ (T.bracket_mem hx hv) _ hw,
    ← C.eval ha hb hab _ hv _ hw',twice_lie k,map_add,C.own a ha _ hx _ hv',zero_add]

theorem invH (ha : a ≠ 0) (t) (ht : t ∈ T.H) (x) (hx : x ∈ T.X a) (y) (hy : y ∈ T.X a) :
    C.B ⁅t,x⁆ y = C.B x ⁅t,y⁆ := by
  obtain ⟨b,hb,hba⟩ : ∃ b : Index 2, b ≠ 0 ∧ b ≠ a := by
    by_cases h : a = 1
    · subst a; exact ⟨![0,1],by decide⟩
    · exact ⟨1,one_ne_zero,Ne.symm h⟩
  have act (z) (hz : z ∈ T.X a) : ⁅t,z⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) ht hz
  rw [← C.eval hb ha hba _ (act x hx) _ hy,← C.eval hb ha hba _ hx _ (act y hy),twice_lie k,
    map_add,C.derived hb _ ht _ (T.same_mem_H hx hy),zero_add]

theorem nonzero : ∃ d : Index 2, d ≠ 0 ∧ ∃ x ∈ T.X d, ∃ y ∈ T.X d, C.B x y ≠ 0 := by
  obtain ⟨j,hj,t,ht,hne⟩ := C.active
  by_contra! h
  have z {i} (hi : i ≠ 0) {x y} (hx : x ∈ T.X i) (hy : y ∈ T.X i) : C.r j ⁅x,y⁆ = 0 := by
    by_cases e : j = i
    · subst j; exact C.own i hi _ hx _ hy
    rw [C.eval hj hi e _ hx _ hy,h i hi _ hx _ hy]
  let p : Index 2 := ![1,0]
  let q : Index 2 := ![0,1]
  have hp : p ≠ 0 := by decide
  have hq : q ≠ 0 := by decide
  let W := T.X p ⊔ T.X q
  obtain ⟨P,fix,kill⟩ := T.selector 0
  have g : W ⊔ brackets W = ⊤ := T.two_generate hp hq (by decide)
  apply hne
  rw [← fix t ht]
  have mem : t ∈ W ⊔ brackets W := by rw [g]; trivial
  obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨u,hu,u',hu',rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add P,map_add P,kill p hp _ hu,kill q hq _ hu',zero_add,zero_add]
  clear mem hne ht
  induction hv using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hl
    obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_lie,lie_add,lie_add,map_add P,map_add P,map_add P,
      fix _ (T.same_mem_H hr ha),fix _ (T.same_mem_H hs hb),
      kill (p+q) (by decide) _ (T.bracket_mem hr hb),kill (q+p) (by decide) _ (T.bracket_mem hs ha),
      zero_add,add_zero,map_add,z hp hr ha,z hq hs hb,add_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | smul r x _ hx => rw [map_smul,map_smul,hx,smul_zero]

/-- Construction of the input of §2 of Note 22 from scalar characters alone. -/
def forms : T.RootForms where
  B := C.B
  rho a := C.r a
  sym := C.sym
  alt a _ x := by
    change C.r ![0,1] ⁅T.op 0 x,T.op 0 x⁆ + C.r ![1,1] ⁅T.op 1 x,T.op 1 x⁆ = 0
    simp
  nd _ ha := (Compatible.mk C.B C.sym C.inv).nondegenerate C.nonzero ha
  inv := C.inv
  invH _ := C.invH
  eval := C.eval
  strict := C.strict

end Characters

variable [LieAlgebra.IsSimple k L] [IsAlgClosed k] [FiniteDimensional k L]

/-- Note 22, numerical conclusions reduced to the action of H for H ≠ 0. -/
theorem numeric (h : T.H ≠ ⊥ → Nonempty T.Characters) :
    T.Uniform ∧ (∀ d, T.Full d → d = 1 ∨ (Even d ∧ 2^(d/2) ∣ 2*d)) ∧
    ∃ d ∈ ({1,2,4,8} : Finset ℕ), T.Full d := by
  have g : T.Uniform ∧ ∀ d, T.Full d → d = 1 ∨ (Even d ∧ 2^(d/2) ∣ 2*d) := by
    by_cases hz : T.H = ⊥
    · have f := T.zero_full hz
      exact ⟨fun i j hi hj _ _ => (f.2 i hi).trans (f.2 j hj).symm,
        fun d hd => Or.inl ((hd.2 1 one_ne_zero).symm.trans (f.2 1 one_ne_zero))⟩
    · obtain ⟨C⟩ := h hz
      exact ⟨C.forms.uniform, fun d hd => Or.inr (C.forms.flag d hd)⟩
  exact ⟨g.1,g.2,T.rank_two_bound_of_flag g.1 g.2⟩

end LieCharTwo.Frame
