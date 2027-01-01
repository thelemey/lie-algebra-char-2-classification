import LieCharTwo.GlobalDimensions

namespace LieCharTwo.WeightTorus

open Module

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

def Acts (T : Frame k L n) (D : LieDerivation k L L) (f : Index n → k) :=
  ∀ a, ∀ x ∈ T.X a, D x = f a • x

theorem read (T : Frame k L n) (D : LieDerivation k L L) (m : D ∈ Submodule.span k (Set.range T.op)) :
    ∃ f : Index n →+ k, Acts T D f := by
  induction m using Submodule.span_induction with
  | mem y m =>
    obtain ⟨j,rfl⟩ := m
    exact ⟨{ toFun := fun a => scalar k (a j), map_zero' := by simp, map_add' := by intros; simp },fun a x h => h j⟩
  | zero => exact ⟨0,fun _ _ _ => by simp⟩
  | add y z _ _ a b =>
    obtain ⟨f,u⟩ := a
    obtain ⟨g,v⟩ := b
    exact ⟨f+g,fun a x m => by rw [LieDerivation.add_apply,u _ _ m,v _ _ m,← add_smul] <;> rfl⟩
  | smul c y _ a =>
    obtain ⟨f,u⟩ := a
    let g : Index n →+ k :=
      { toFun := fun a => c*f a
        map_zero' := by simp
        map_add' := by intros; simp [mul_add] }
    exact ⟨g,fun a x m => by rw [LieDerivation.smul_apply,u _ _ m,smul_smul] <;> rfl⟩

theorem realize (T : Frame k L n) (f : Index n →+ k) :
    ∃ D ∈ Submodule.span k (Set.range T.op), Acts T D f := by
  let v (i : Fin n) : Index n := Pi.single i 1
  let D (i : Fin n) := f (v i) • T.op i
  refine ⟨∑ i, D i,Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)),fun a x m => ?_⟩
  have g (i : Fin n) : D i x = f (Pi.single i (a i)) • x := by
    unfold D
    rw [LieDerivation.smul_apply,m i]
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (a i) with e|e <;> simp [e,v]
  have z (s : Finset (Fin n)) :
      (∑ i ∈ s, D i) x = f (∑ i ∈ s, (Pi.single i (a i) : Index n)) • x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,LieDerivation.add_apply,ih,g,map_add,add_smul]
  have e : (∑ i, (Pi.single i (a i) : Index n)) = a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [z,e]

variable [FiniteDimensional k L] {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L}
  (h : AxisSections.Special T i r t)

def Affine (r g : Index n → k) : Prop :=
  ∀ a b, r a = 0 → r b = 0 → g (a+b) = g a + g b + g 0

include h in
theorem extend (g : Index n → k) (p : Affine r g) :
    ∃ f : Index n →+ k, ∀ a, r a = 0 → f (i+a) = g a := by
  classical
  let F (a : Index n) := if r a = 0 then g a + g 0 else g (i+a)
  have e (a) (z : r a = 0) : F a = g a + g 0 := if_pos z
  have o (a) (z : r a = 1) : F a = g (i+a) := if_neg (z.trans_ne one_ne_zero)
  have m (a b) : F (a+b) = F a + F b := by
    rcases AxisLabels.bit.mp (h.bit a) with u|u <;> rcases AxisLabels.bit.mp (h.bit b) with v|v
    · rw [e (a+b) (by rw [h.add,u,v,zero_add]),e a u,e b v,p _ _ u v]; abel
    · rw [o (a+b) (by rw [h.add,u,v,zero_add]),e a u,o b v,add_left_comm i,
        p a (i+b) u (by rw [h.add,h.axis,v,PencilElimination.twice (k := k)])]; abel
    · rw [o (a+b) (by rw [h.add,u,v,add_zero]),o a u,e b v,← add_assoc,
        p (i+a) b (by rw [h.add,h.axis,u,PencilElimination.twice (k := k)]) v]; abel
    have d := p (i+a) (i+b) (by rw [h.add,h.axis,u,PencilElimination.twice (k := k)])
      (by rw [h.add,h.axis,v,PencilElimination.twice (k := k)])
    rw [add_add_add_comm,SectionWeights.twice,zero_add] at d
    rw [e (a+b) (by rw [h.add,u,v,PencilElimination.twice (k := k)]),o a u,o b v,d,
      add_assoc (_ + _),PencilElimination.twice (k := k),add_zero]
  let f : Index n →+ k :=
    { toFun := F
      map_zero' := by rw [e _ (GlobalCount.zero h),PencilElimination.twice (k := k)]
      map_add' := m }
  refine ⟨f,fun a z => ?_⟩
  change F (i+a) = g a
  rw [o (i+a) (by rw [h.add,h.axis,z,add_zero]),SectionWeights.back]

include h in
theorem iff_affine (g : Index n → k) : Affine r g ↔
    ∃ D ∈ Submodule.span k (Set.range T.op), ∀ a, r a = 0 → ∀ x ∈ T.X (i+a), D x = g a • x := by
  constructor
  · intro p
    obtain ⟨f,m⟩ := extend h g p
    obtain ⟨D,s,b⟩ := realize T f
    exact ⟨D,s,fun a z x l => by rw [b _ _ l,m a z]⟩
  rintro ⟨D,s,m⟩
  obtain ⟨f,b⟩ := read T D s
  have e (a) (z : r a = 0) : g a = f (i+a) := by
    have t := (GlobalDimensions.odd h (i+a) (by rw [h.add,h.axis,z,add_zero])).1
    haveI : Nontrivial (T.X (i+a)) := finrank_pos_iff.mp (by omega : 0 < finrank k (T.X (i+a)))
    obtain ⟨x,n⟩ := exists_ne (0 : T.X (i+a))
    exact smul_left_injective k (show (x : L) ≠ 0 from fun e => n (Subtype.ext e))
      ((m a z _ x.property).symm.trans (b _ _ x.property))
  intro a c u v
  rw [e (a+c) (by rw [h.add,u,v,zero_add]),e a u,e c v,e 0 (GlobalCount.zero h),add_zero]
  simp only [map_add]
  rw [add_add_add_comm,PencilElimination.twice (k := k),zero_add,add_comm _ (f i)]

end LieCharTwo.WeightTorus
