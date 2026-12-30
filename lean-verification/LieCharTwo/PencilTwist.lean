import LieCharTwo.PencilLabels

namespace LieCharTwo.PencilTwist

open FanoDirections PencilLabels

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

/-- A two-by-two addition table with two possible outputs is forced by one entry. -/
theorem table {U : Type*} [AddCommGroup U] (p q r : Bit → U)
    (hp : Function.Injective p) (hq : Function.Injective q) (hr : Function.Injective r)
    (closed : ∀ i j, ∃ l, p i + q j = r l) {d : Bit} (base : p 0 + q 0 = r d) :
    ∀ i j, p i + q j = r (i+j+d) := by
  choose f hf using closed
  have init : f 0 0 = d := hr ((hf _ _).symm.trans base)
  have swap : ∀ g : Bit → Bit, Function.Injective g → ∀ i, g i = i + g 0 := by
    intro g hg i
    have t : g 0 ≠ g 1 := hg.ne (by decide)
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) i with h | h
    · rw [h,zero_add]
    rw [h]; exact (show ∀ u v : Bit, u ≠ v → v = 1+u by decide) _ _ t
  have row (j : Bit) : Function.Injective (fun i => f i j) := by
    intro i l e
    apply hp; apply add_right_cancel (b := q j)
    rw [hf,hf,show f i j = f l j from e]
  have col : Function.Injective (f 0) := by
    intro j l e
    apply hq; apply add_left_cancel (a := p 0)
    rw [hf,hf,e]
  intro i j
  have eq : f i j = i + f 0 j := swap _ (row j) i
  rw [hf,eq,swap _ col j,init,add_assoc]

def Pair (i j : I) := i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j

def point (u : I → Bit → I → k) (i j : I) (e : Bit) : I → k := fun l => u i e l / u i e j

structure Directions (u : I → Bit → I → k) : Prop where
  add : ∀ i e j l, u i e (j+l) = u i e j + u i e l
  diag : ∀ i e, u i e i = 0
  zero : ∀ e i, u 0 e i = 0
  nz : ∀ i j, Pair i j → ∀ e, u i e j ≠ 0
  distinct : ∀ i j, Pair i j → Function.Injective (point u i j)
  closed : ∀ i j, Pair i j → ∀ e f, ∃ g, point u i j e + point u j i f = point u (i+j) i g

variable {u : I → Bit → I → k}

theorem flip {i j : I} (ij : Pair i j) : Pair j i := ⟨ij.2.1,ij.1,ij.2.2.symm⟩

theorem plus {i j : I} (ij : Pair i j) : Pair (i+j) i := by
  have t : ∀ i j : I, i ≠ j → i+j ≠ 0 := by decide
  exact ⟨t i j ij.2.2,ij.1,fun e => ij.2.1 (add_eq_left.mp e)⟩

omit [CharP k 2] in
theorem other (h : Directions u) (i j : I) (e : Bit) : point u i (i+j) e = point u i j e := by
  funext l; simp [point,h.add,h.diag]

noncomputable def twist (h : Directions u) (i j : I) : Bit := by
  classical
  exact if ij : Pair i j then (h.closed i j ij 0 0).choose else 0

omit [CharP k 2] in
theorem base (h : Directions u) {i j : I} (ij : Pair i j) :
    point u i j 0 + point u j i 0 = point u (i+j) i (twist h i j) := by
  unfold twist; rw [dite_eq_left ij]; exact (h.closed i j ij 0 0).choose_spec

omit [CharP k 2] in
theorem law (h : Directions u) {i j : I} (ij : Pair i j) (e f : Bit) :
    point u i j e + point u j i f = point u (i+j) i (e+f+twist h i j) :=
  table _ _ _ (h.distinct i j ij) (h.distinct j i (flip ij)) (h.distinct _ _ (plus ij))
    (h.closed i j ij) (base h ij) e f

omit [CharP k 2] in
theorem swap (h : Directions u) (i j : I) : twist h i j = twist h j i := by
  by_cases ij : Pair i j
  · apply h.distinct _ _ (plus ij)
    have e := base h (flip ij)
    rw [add_comm j i] at e
    have g (a : Bit) : point u (i+j) j a = point u (i+j) i a := by
      have z : ∀ x : I, x+x = 0 := by decide
      have t := other h (i+j) i a
      rwa [add_right_comm, z, zero_add] at t
    rw [← base h ij,← g,← e,add_comm]
  · have ji : ¬Pair j i := fun t => ij (flip t)
    simp [twist,ij,ji]

theorem cycle (h : Directions u) (i j : I) : twist h i (i+j) = twist h i j := by
  have z : ∀ i : I, i+i = 0 := by decide
  by_cases ij : Pair i j
  · have t := law h (flip (plus ij)) 0 (twist h i j)
    rw [other h,← base h ij,← add_assoc,CharTwo.add_self_eq_zero,zero_add,
      ← add_assoc,z,zero_add,zero_add] at t
    have g := h.distinct _ _ (flip ij) t.symm
    exact (CharTwo.add_eq_zero.mp g).symm
  · have n : ¬Pair i (i+j) := by
      intro q
      have r := flip (plus q)
      rw [← add_assoc,z,zero_add] at r
      contradiction
    simp [twist,ij,n]

/-- The twist and all its plane symmetries are consequences of local two-point closure. -/
theorem exclude (h : Directions u) (X : I → Bit → Submodule k L)
    (sep : ∀ i e f, e ≠ f → Disjoint (X i e) (X i f))
    (exists0 : ∀ i, i ≠ 0 → ∃ x ∈ X i 0, x ≠ 0)
    (reg : ∀ i j, Pair i j → ∃ x ∈ X i 0, ∀ e, ∀ y ∈ X j e, y ≠ 0 → ⁅x,y⁆ ≠ 0)
    (grade : ∀ i j, Pair i j → ∀ e f g,
      point u i j e + point u j i f = point u (i+j) i g →
      ∀ x ∈ X i e, ∀ y ∈ X j f, ⁅x,y⁆ ∈ X (i+j) g)
    (ne : u a 0 c / u a 0 b ≠ u a 1 c / u a 1 b) : False := by
  have tr : Grading (twist h) X := by
    refine ⟨?_,?_,swap h,cycle h,sep,exists0,fun i j hi hj d => reg i j ⟨hi,hj,d⟩,?_⟩
    · intro i; simp [twist,Pair]
    · intro i; simp [twist,Pair]
    · intro i j hi hj d e f
      exact grade i j ⟨hi,hj,d⟩ e f _ (law h ⟨hi,hj,d⟩ e f)
  exact no_double tr u h.add h.diag h.zero (fun i e j hi hj d => h.nz i j ⟨hi,hj,d⟩ e)
    (fun _ _ hi hj d e f l => congrFun (law h ⟨hi,hj,d⟩ e f) l) ne

end LieCharTwo.PencilTwist
