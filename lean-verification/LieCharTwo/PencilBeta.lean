import LieCharTwo.PencilPropagation

namespace LieCharTwo.PencilBeta

open Module FanoDirections PencilLabels PencilTwist PencilAction PencilPlanes PencilCoordinates PencilPropagation

variable {k : Type*} [Field k] {h : I → I → k} {i j l : I}

theorem symmetry (p : Lines h) (ij : Pair i j) : h i j = h j i := by
  by_cases ai : a = i
  · subst i; exact (p.base j).symm
  by_cases aj : a = j
  · subst j; exact p.base i
  have ia : Pair a i := ⟨by decide,ij.1,ai⟩
  have ja : Pair a j := ⟨by decide,ij.2.1,aj⟩
  have aa : a+a = 0 := by decide
  by_cases eq : a = i+j
  · have g : a+i = j := by rw [eq,add_right_comm,show i+i = 0 from (show ∀ x : I, x+x = 0 by decide) i,zero_add]
    rw [← g,through p ij.1 ai,p.add,p.base,p.diag,add_zero]
  have uv : Pair (a+i) (a+j) := ⟨(plus ia).1,(plus ja).1,fun e => ij.2.2 (add_left_cancel e)⟩
  have sum : (a+i)+(a+j) = i+j := by rw [add_add_add_comm,aa,zero_add]
  have ij' : Pair (i+j) (a+i) := sum ▸ plus uv
  have nz {x y : I} (g : Pair x y) := p.nz _ _ g.1 g.2.1 g.2.2
  have add := p.nz a (i+j) ia.1 (plus ij).1 eq
  rw [p.add] at add
  apply cross (u := h (i+j) i) (nz ia) (nz ja) add
  · have e := p.plane i j ij.1 ij.2.1 ij.2.2 a
    rw [p.base i,p.base j,p.base (i+j),p.add] at e
    have g := nz ij
    have f := nz (flip ij)
    have t := nz (plus ij)
    field_simp at e
    linear_combination e
  · have e := p.plane _ _ uv.1 uv.2.1 uv.2.2 a
    have x : h (a+i) (a+j) = h i j+(h a i+h a j) := by
      rw [through p ij.1 ai,p.add,p.add,p.diag,p.base i]; ring
    have y : h (a+j) (a+i) = h j i+(h a i+h a j) := by
      rw [through p ij.2.1 aj,p.add,p.add,p.diag,p.base j]; ring
    have z : h (i+j) (a+i) = h (i+j) i+(h a i+h a j) := by
      rw [p.add,p.base (i+j),p.add,add_comm]
    have g := nz uv
    have f := nz (flip uv)
    have t := nz ij'
    rw [sum,p.base (a+i),p.base (a+j),p.base (i+j),p.add a a i,p.add a a j,p.add a i j,
      p.diag,zero_add,zero_add] at e
    field_simp at e
    rw [x,y,z] at e
    linear_combination e

variable {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] [CharP k 2] {W : I → Submodule k L} {p : Forms k W}

theorem choose_ray (sys : System p) (i : I) : ∃ u : I → k, Ray i u ∧
    (i = 0 → ∀ v, u v = 0) ∧ ∀ j l, Pair i j → (op (p i) j l).HasEigenvalue (u l / u j) := by
  by_cases hi : i = 0
  · refine ⟨fun _ => 0,⟨by simp, rfl,?_⟩,by simp,?_⟩ <;> simp [Pair,hi]
  obtain ⟨j,hj,ne⟩ := (show ∀ x : I, ∃ y, y ≠ 0 ∧ x ≠ y by decide) i
  obtain ⟨l,g⟩ := PencilPropagation.basis i j ⟨hi,hj,ne⟩
  obtain ⟨t,ht,_⟩ := PencilPropagation.unique sys g
  obtain ⟨u,hu,_,ev⟩ := direction (p i) g ht
  exact ⟨u,hu,by simp [hi],ev⟩

/-- Normalize all seven eigendirections by one alternating binary pairing. -/
theorem pairing (sys : System p) : ∃ β : I → I → k,
    (∀ i j l, β i (j+l) = β i j + β i l) ∧ (∀ i j, β i j = β j i) ∧
    (∀ i, β i i = 0) ∧ (∀ i j, Pair i j → β i j ≠ 0) ∧
    ∀ i j l, Pair i j → (op (p i) j l).HasEigenvalue (β i l / β i j) := by
  choose u ray zero ev using choose_ray sys
  have add := fun i => (ray i).add
  have diag := fun i => (ray i).diag
  have nz := fun i j (ij : Pair i j) => (ray i).nz j ij
  have rel (i j : I) (ij : Pair i j) : ∀ l,
      u i l / u i j + u j l / u j i = u (i+j) l / u (i+j) i := by
    obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
    obtain ⟨m⟩ := sys.act _ _ _ g
    have out := translate m.xy (ev i j l ij) (ev j i l (flip ij))
    have eq := (PencilPropagation.unique sys (permute _ _ _ g).2.2).unique out (ev _ _ _ (plus ij))
    have v : u (i+j) j = u (i+j) i := by
      have t := add (i+j) (i+j) i
      rw [add_right_comm,show i+i = 0 from (show ∀ x : I, x+x = 0 by decide) i,zero_add,diag,zero_add] at t
      exact t
    apply fun a => congrFun (extend g (fun r => u i r / u i j + u j r / u j i)
      (fun r => u (i+j) r / u (i+j) i) ?_ ?_ ?_ ?_ eq) a
    · intros; simp only [add,add_div]; abel
    · intros; simp [add,add_div]
    · simp [diag,nz _ _ (flip ij),nz _ _ (plus ij)]
    · simp [diag,v,nz _ _ ij,nz _ _ (plus ij)]
  obtain ⟨b,hb,rat⟩ := normalize u add diag (zero _ rfl)
    (fun i j x y e => nz _ _ ⟨x,y,e⟩) (fun i j x y e => rel _ _ ⟨x,y,e⟩)
  have z (i : I) : b i 0 = 0 := by simpa using hb.add i 0 0
  refine ⟨fun i j => if i = 0 then 0 else b i j,?_,?_,?_,?_,?_⟩
  · intro i j l; by_cases hi : i = 0 <;> simp [hi,hb.add]
  · intro i j
    by_cases hi : i = 0
    · simp [hi,z]
    by_cases hj : j = 0
    · simp [hj,z]
    by_cases e : i = j
    · simp [e]
    simp [hi,hj,symmetry hb (show Pair i j from ⟨hi,hj,e⟩)]
  · intro i; simp [hb.diag]
  · intro i j ij; simp [ij.1,hb.nz _ _ ij.1 ij.2.1 ij.2.2]
  · intro i j l ij; simpa only [ite_eq_right ij.1,rat] using ev _ _ l ij

end LieCharTwo.PencilBeta
