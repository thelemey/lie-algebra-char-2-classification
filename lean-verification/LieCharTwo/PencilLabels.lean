import LieCharTwo.FanoDirections

namespace LieCharTwo.PencilLabels

open FanoDirections

abbrev Bit := ZMod 2
abbrev Label := I × Bit
abbrev Twist := I → I → Bit

def join (d : Twist) (x y : Label) : Label := (x.1+y.1,x.2+y.2+d x.1 y.1)

structure Coherent (d : Twist) : Prop where
  zero : ∀ i, d i 0 = 0
  same : ∀ i, d i i = 0
  flip : ∀ i j, d i j = d j i
  assoc : ∀ i j l, d i j + d (i+j) l = d j l + d i (j+l)

variable {d : Twist}

theorem commute (p : Coherent d) (x y : Label) : join d x y = join d y x := by
  simp only [join,p.flip x.1 y.1,add_comm x.1 y.1,add_comm x.2 y.2]

theorem assoc (p : Coherent d) (x y z : Label) :
    join d (join d x y) z = join d x (join d y z) := by
  simp only [join,Prod.mk.injEq,add_assoc,true_and]
  rw [add_left_comm (d x.1 y.1),p.assoc]

def lift (d : Twist) (p : I → Label) : Prop := ∀ i j, p (i+j) = join d (p i) (p j)

theorem combine (p : Coherent d) {f g : I → Label} (hf : lift d f) (hg : lift d g) :
    lift d (fun i => join d (f i) (g i)) := by
  intro i j
  change join d (f (i+j)) (g (i+j)) = _
  rw [hf,hg,assoc p,assoc p,← assoc p (f j),commute p (f j) (g i),assoc p]

def bit (r : Fin 3) (i : I) : Label := (Pi.single r (i r),0)

theorem single (p : Coherent d) (r : Fin 3) : lift d (bit r) := by
  intro i j
  simp only [bit,join,Pi.add_apply,Pi.single_add,Prod.mk.injEq,true_and,zero_add]
  have two : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases two (i r) with hi | hi <;> rcases two (j r) with hj | hj <;>
    simp [hi,hj,p.zero,p.same,p.flip 0]

/-- An explicit linear section of the binary extension, without enumerating twists. -/
theorem section_exists (p : Coherent d) : ∃ s : I → Bit, ∀ i j, s (i+j) = s i + s j + d i j := by
  let f := fun i => join d (bit 0 i) (join d (bit 1 i) (bit 2 i))
  have h : lift d f := combine p (single p 0) (combine p (single p 1) (single p 2))
  have e (i : I) : (f i).1 = i := by
    funext j; fin_cases j <;> simp [f,join,bit]
  refine ⟨fun i => (f i).2,fun i j => ?_⟩
  change (f (i+j)).2 = _
  rw [h i j]
  simp only [join,e]

variable {k : Type*} [Field k]

/-- The selected representatives can be scaled independently on the seven lines. -/
theorem normalize (u : I → I → k) (add : ∀ i j l, u i (j+l) = u i j + u i l)
    (diag : ∀ i, u i i = 0) (zero : ∀ i, u 0 i = 0)
    (nz : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → u i j ≠ 0)
    (plane : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ l,
      u i l / u i j + u j l / u j i = u (i+j) l / u (i+j) i) :
    ∃ h, Lines h ∧ ∀ i j l, h i l / h i j = u i l / u i j := by
  let r (i : I) := if i = a ∨ i = 0 then (u a b)⁻¹ else (u a b)⁻¹ * u a i / u i a
  have ab := nz a b (by decide) (by decide) (by decide)
  have nr (i : I) : r i ≠ 0 := by
    unfold r
    split_ifs with e
    · exact inv_ne_zero ab
    push Not at e
    exact div_ne_zero (mul_ne_zero (inv_ne_zero ab) (nz a i (by decide) e.2 e.1.symm))
      (nz i a e.2 (by decide) e.1)
  let h := fun i j => r i * u i j
  have rat (i j l : I) : h i l / h i j = u i l / u i j := mul_div_mul_left _ _ (nr i)
  refine ⟨h,⟨?_,?_,?_,?_,?_,?_⟩,rat⟩
  · intro i j l; simp [h,add,mul_add]
  · intro i; simp [h,diag]
  · exact fun i j hi hj ne => mul_ne_zero (nr i) (nz i j hi hj ne)
  · intro i
    by_cases e : i = a
    · subst i; rfl
    by_cases g : i = 0
    · subst i
      have z : u a 0 = 0 := by simpa using add a 0 0
      simp [h,zero,z]
    simp [h,r,e,g,div_mul_cancel₀ _ (nz i a g (by decide) e)]
  · simp [h,r,ab]
  · intro i j hi hj ne l; rw [rat,rat,rat]; exact plane i j hi hj ne l

/-- No two-sheeted system of lines can satisfy the plane rule and a coherent twist. -/
theorem collapse [CharP k 2] (p : Coherent d) (u : I → Bit → I → k)
    (add : ∀ i e j l, u i e (j+l) = u i e j + u i e l)
    (diag : ∀ i e, u i e i = 0) (zero : ∀ e i, u 0 e i = 0)
    (nz : ∀ i e j, i ≠ 0 → j ≠ 0 → i ≠ j → u i e j ≠ 0)
    (plane : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ e f l,
      u i e l / u i e j + u j f l / u j f i = u (i+j) (e+f+d i j) l / u (i+j) (e+f+d i j) i) :
    u a 0 c / u a 0 b = u a 1 c / u a 1 b := by
  obtain ⟨s,hs⟩ := section_exists p
  let w := fun i => u i (s i)
  let v := fun i => u i (s i+1)
  have t : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ l,
      w i l / w i j + w j l / w j i = w (i+j) l / w (i+j) i := by
    intro i j hi hj ne l; unfold w; rw [hs]; exact plane i j hi hj ne _ _ _
  obtain ⟨h,lines,rat⟩ := normalize w (fun i => add i _) (fun i => diag i _) (zero _)
    (fun i => nz i _) t
  have e : v a c / v a b = h a c / h a b := by
    apply FanoDirections.unique lines v (fun i => nz i _)
    intro i j hi hj ne l
    rw [rat,rat,sub_eq_sub_iff_add_eq_add]
    unfold w v
    rw [plane i j hi hj ne,add_comm (u j _ _ / _),plane i j hi hj ne,
      show s i + 1 + s j = s i + (s j + 1) by ac_rfl]
  rw [rat] at e
  unfold w v at e
  rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (s a) with ha | ha
  · simpa [ha] using e.symm
  · simpa [ha,CharTwo.add_self_eq_zero] using e

/-- Labeled subspaces of the seven weights. A regular vector is required only
in the chosen zero sheet, and may depend on the target weight. -/
structure Grading {L : Type*} [LieRing L] [LieAlgebra k L] (d : Twist)
    (X : I → Bit → Submodule k L) : Prop where
  zero : ∀ i, d i 0 = 0
  same : ∀ i, d i i = 0
  flip : ∀ i j, d i j = d j i
  cycle : ∀ i j, d i (i+j) = d i j
  separate : ∀ i e f, e ≠ f → Disjoint (X i e) (X i f)
  nonempty : ∀ i, i ≠ 0 → ∃ x ∈ X i 0, x ≠ 0
  regular : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∃ x ∈ X i 0,
    ∀ e, ∀ y ∈ X j e, y ≠ 0 → ⁅x,y⁆ ≠ 0
  graded : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ e f, ∀ x ∈ X i e, ∀ y ∈ X j f,
    ⁅x,y⁆ ∈ X (i+j) (e+f+d i j)

variable {L : Type*} [LieRing L] [LieAlgebra k L] {X : I → Bit → Submodule k L}

def Free (i j l : I) := i ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ i+j ≠ l

theorem isolated (p : Grading d X) {i j l : I} (ind : Free i j l) :
    d i j + d (i+j) l = d j l + d (j+l) i ∨ d i j + d (i+j) l = d i l + d (i+l) j := by
  obtain ⟨hi,hj,hl,ij,jl,il,ne⟩ := ind
  have nn : ∀ a b : I, a ≠ b → a+b ≠ 0 := by decide
  have zz : ∀ a : I, a+a = 0 := by decide
  have n1 : j+l ≠ i := by intro e; apply ne; rw [← e,add_right_comm,zz,zero_add]
  have n2 : i+l ≠ j := by intro e; apply ne; rw [← e,← add_assoc,zz,zero_add]
  obtain ⟨x,hx,rx⟩ := p.regular i j hi hj ij
  obtain ⟨y,hy,ny⟩ := p.nonempty j hj
  obtain ⟨z,hz,rz⟩ := p.regular l (i+j) hl (nn _ _ ij) ne.symm
  have xy := p.graded i j hi hj ij 0 0 x hx y hy
  have yz := p.graded j l hj hl jl 0 0 y hy z hz
  have xz := p.graded i l hi hl il 0 0 x hx z hz
  simp only [zero_add] at xy yz xz
  have t := p.graded l (i+j) hl (nn _ _ ij) ne.symm _ _ z hz _ xy
  have r := p.graded i (j+l) hi (nn _ _ jl) n1.symm _ _ x hx _ yz
  have s := p.graded j (i+l) hj (nn _ _ il) n2.symm _ _ y hy _ xz
  rw [zero_add,p.flip l,add_comm l] at t
  rw [zero_add,p.flip i (j+l),← add_assoc] at r
  rw [zero_add,p.flip j (i+l),← add_assoc,add_comm j i] at s
  by_contra! h
  have e := (show ∀ a b c : Bit, a ≠ b → a ≠ c → b = c by decide) _ _ _ h.1 h.2
  rw [← e] at s
  apply rz _ _ xy (rx _ _ hy ny)
  apply (Submodule.disjoint_def.mp (p.separate _ _ _ h.1)) _ t
  rw [← lie_skew,lie_lie]
  exact Submodule.neg_mem _ (Submodule.sub_mem _ r s)

/-- Jacobi on independent triples supplies the cocycle law. Dependent triples
use only the common twist on each plane. -/
theorem coherent (p : Grading d X) : Coherent d := by
  refine ⟨p.zero,p.same,p.flip,?_⟩
  intro i j l
  have z (x : I) : d 0 x = 0 := by rw [p.flip,p.zero]
  have zz : ∀ a : I, a+a = 0 := by decide
  by_cases hi : i = 0
  · simp [hi,z]
  by_cases hj : j = 0
  · simp [hj,z,p.zero]
  by_cases hl : l = 0
  · simp [hl,p.zero]
  by_cases ij : i = j
  · subst j; rw [p.same,zz,z,p.cycle,zero_add,CharTwo.add_self_eq_zero]
  by_cases jl : j = l
  · subst l; rw [p.same,zz,p.zero,p.flip (i+j),add_comm i j,p.cycle,p.flip j i,
      CharTwo.add_self_eq_zero,zero_add]
  by_cases il : i = l
  · subst l; rw [p.flip j i,p.flip (i+j),p.cycle,add_comm j i,p.cycle]
  by_cases ne : i+j = l
  · subst l; rw [p.same,add_comm i j,p.cycle,p.flip j i,← add_assoc j j i,zz,zero_add,p.same]
  have rot : j+l ≠ i := by intro e; apply ne; rw [← e,add_right_comm,zz,zero_add]
  have t := isolated p (i := i) (j := j) (l := l) ⟨hi,hj,hl,ij,jl,il,ne⟩
  have u := isolated p (i := j) (j := l) (l := i) ⟨hj,hl,hi,jl,Ne.symm il,Ne.symm ij,rot⟩
  rw [p.flip l i,add_comm l i,p.flip j i,add_comm j i] at u
  rw [p.flip i (j+l)]
  exact t.elim id fun e => u.elim (fun f => e.trans f.symm) Eq.symm

/-- Notes 206 §§3–4, starting from the graded bracket and the ratios of the two lines. -/
theorem no_double [CharP k 2] (p : Grading d X) (u : I → Bit → I → k)
    (add : ∀ i e j l, u i e (j+l) = u i e j + u i e l)
    (diag : ∀ i e, u i e i = 0) (zero : ∀ e i, u 0 e i = 0)
    (nz : ∀ i e j, i ≠ 0 → j ≠ 0 → i ≠ j → u i e j ≠ 0)
    (plane : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ e f l,
      u i e l / u i e j + u j f l / u j f i = u (i+j) (e+f+d i j) l / u (i+j) (e+f+d i j) i)
    (distinct : u a 0 c / u a 0 b ≠ u a 1 c / u a 1 b) : False :=
  distinct (collapse (coherent p) u add diag zero nz plane)

end LieCharTwo.PencilLabels
