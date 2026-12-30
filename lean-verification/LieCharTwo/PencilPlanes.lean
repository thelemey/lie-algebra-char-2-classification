import LieCharTwo.PencilTwist
import LieCharTwo.PencilChange

namespace LieCharTwo.PencilPlanes

open Module FanoDirections PencilLabels PencilTwist PencilAction

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

variable {u : I → Bit → I → k} {X : I → Bit → Submodule k L} {i j : I}

/-- Three weight spaces of a plane, read in the external coordinate l. -/
structure Chart (u : I → Bit → I → k) (X : I → Bit → Submodule k L) (i j : I) where
  l : I
  basis : PencilLabels.Free i j l
  V : Submodule k L
  W : Submodule k L
  Z : Submodule k L
  A : End k V
  B : End k W
  D : End k Z
  act : Mixed A B D
  bracket : ∀ x y, (act.mul x y : L) = ⁅(x : L),(y : L)⁆
  left : ∀ e, A.HasEigenvalue (point u i j e l)
  right : ∀ f, B.HasEigenvalue (point u j i f l)
  out : ∀ t, D.HasEigenvalue t → ∃ g, t = point u (i+j) i g l
  separate : Function.Injective (fun e => point u i j e l)
  first : ∀ e, X i e = (A.maxGenEigenspace (point u i j e l)).map V.subtype
  second : ∀ f, X j f = (B.maxGenEigenspace (point u j i f l)).map W.subtype
  third : ∀ g, X (i+j) g = (D.maxGenEigenspace (point u (i+j) i g l)).map Z.subtype

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 2048 in
theorem cover : ∀ i j l : I, PencilLabels.Free i j l → ∀ x : I, x = 0 ∨ x = i ∨ x = j ∨ x = l ∨
    x = i+j ∨ x = i+l ∨ x = j+l ∨ x = i+j+l := by
  unfold PencilLabels.Free
  decide +kernel

omit [CharP k 2] in
theorem extend {l : I} (b : PencilLabels.Free i j l) (f g : I → k)
    (af : ∀ v w, f (v+w) = f v + f w) (ag : ∀ v w, g (v+w) = g v + g w)
    (hi : f i = g i) (hj : f j = g j) (hl : f l = g l) : f = g := by
  have zf : f 0 = 0 := by simpa using af 0 0
  have zg : g 0 = 0 := by simpa using ag 0 0
  funext x
  rcases cover i j l b x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [af,ag,hi,hj,hl,zf,zg]

omit [CharP k 2] in
theorem closure [IsAlgClosed k] [FiniteDimensional k L] (p : Chart u X i j)
    (add : ∀ i e j l, u i e (j+l) = u i e j + u i e l)
    (diag : ∀ i e, u i e i = 0) (nz : ∀ i j, Pair i j → ∀ e, u i e j ≠ 0)
    (e f : Bit) : ∃ g, point u i j e + point u j i f = point u (i+j) i g := by
  obtain ⟨g,hg⟩ := p.out _ (translate p.act (p.left e) (p.right f))
  have ij : Pair i j := ⟨p.basis.1,p.basis.2.1,p.basis.2.2.2.1⟩
  have v : u (i+j) g j = u (i+j) g i := by
    have zz : ∀ a : I, a+a = 0 := by decide
    have t := add (i+j) g (i+j) i
    rwa [add_right_comm,zz,zero_add,diag,zero_add] at t
  refine ⟨g,extend p.basis _ _ ?_ ?_ ?_ ?_ hg⟩
  · intro x y; simp only [point,Pi.add_apply,add,add_div]; abel
  · intro x y; simp [point,add,add_div]
  · simp [point,diag,nz _ _ (flip ij),nz _ _ (plus ij)]
  · simp [point,diag,v,nz _ _ ij,nz _ _ (plus ij)]

omit [CharP k 2] in
theorem bracket (p : Chart u X i j) {e f g : Bit}
    (eq : point u i j e + point u j i f = point u (i+j) i g)
    (x : L) (hx : x ∈ X i e) (y : L) (hy : y ∈ X j f) : ⁅x,y⁆ ∈ X (i+j) g := by
  rw [p.first] at hx
  rw [p.second] at hy
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rw [p.third,← eq]
  exact ⟨_,PencilChange.graded p.act hx hy,p.bracket x y⟩

omit [CharP k 2] in
theorem regular [IsAlgClosed k] [FiniteDimensional k L] (p : Chart u X i j) :
    ∃ x ∈ X i 0, ∀ e, ∀ y ∈ X j e, y ≠ 0 → ⁅x,y⁆ ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := PencilChange.regular p.act (p.left 0)
  rw [p.first]
  refine ⟨x,⟨x,hx,rfl⟩,?_⟩
  intro e y hy ny
  rw [p.second] at hy
  obtain ⟨y,_,rfl⟩ := hy
  have t : y ≠ 0 := by rintro rfl; exact ny rfl
  exact fun z => nx y t (Submodule.coe_eq_zero.mp ((p.bracket x y).trans z))

omit [CharP k 2] in
theorem separate (p : Chart u X i j) {e f : Bit} (h : e ≠ f) : Disjoint (X i e) (X i f) := by
  rw [p.first,p.first]
  exact Submodule.disjoint_map p.V.subtype_injective
    (p.A.disjoint_genEigenspace (p.separate.ne h) ⊤ ⊤)

omit [CharP k 2] in
theorem nonzero (p : Chart u X i j) : ∃ x ∈ X i 0, x ≠ 0 := by
  obtain ⟨x,hx,ne⟩ := (Submodule.ne_bot_iff _).mp (End.hasEigenvalue_iff.mp (p.left 0))
  rw [p.first]
  exact ⟨x,⟨_,End.eigenspace_le_maxGenEigenspace hx,rfl⟩,fun e => ne (Submodule.coe_eq_zero.mp e)⟩

/-- Two distinct eigendirections over every weight are impossible. The local
hypotheses concern just one external coordinate on each ordered plane. -/
theorem impossible [IsAlgClosed k] [FiniteDimensional k L]
    (charts : ∀ i j, Pair i j → Nonempty (Chart u X i j))
    (add : ∀ i e j l, u i e (j+l) = u i e j + u i e l)
    (diag : ∀ i e, u i e i = 0) (zero : ∀ e i, u 0 e i = 0)
    (nz : ∀ i j, Pair i j → ∀ e, u i e j ≠ 0) (empty : ∀ e, X 0 e = ⊥) : False := by
  have at_i (i : I) (hi : i ≠ 0) : ∃ j, Nonempty (Chart u X i j) := by
    obtain ⟨j,hj,ne⟩ := (show ∀ x : I, ∃ y, y ≠ 0 ∧ x ≠ y by decide) i
    exact ⟨j,charts _ _ ⟨hi,hj,ne⟩⟩
  have dirs : Directions u := by
    refine ⟨add,diag,zero,nz,?_,?_⟩
    · intro i j ij e f t
      obtain ⟨p⟩ := charts i j ij
      exact p.separate (congrFun t p.l)
    · intro i j ij
      obtain ⟨p⟩ := charts i j ij
      exact closure p add diag nz
  apply exclude dirs X
  · intro i e f ne
    by_cases hi : i = 0
    · subst i; simp [empty]
    obtain ⟨_,⟨p⟩⟩ := at_i i hi
    exact separate p ne
  · intro i hi
    obtain ⟨_,⟨p⟩⟩ := at_i i hi
    exact nonzero p
  · intro i j ij
    obtain ⟨p⟩ := charts i j ij
    exact regular p
  · intro i j ij e f g eq
    obtain ⟨p⟩ := charts i j ij
    exact bracket p eq
  · intro eq
    have ab : Pair a b := by unfold Pair; decide
    apply (show (0 : Bit) ≠ 1 by decide)
    apply dirs.distinct a b ab
    apply extend (show PencilLabels.Free a b c by unfold PencilLabels.Free; decide)
    · intro i j; simp [point,add,add_div]
    · intro i j; simp [point,add,add_div]
    · simp [point,diag]
    · simp [point,nz a b ab]
    · exact eq

end LieCharTwo.PencilPlanes
