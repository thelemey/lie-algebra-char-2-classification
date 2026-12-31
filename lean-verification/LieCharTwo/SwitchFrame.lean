import LieCharTwo.SwitchAxis

namespace LieCharTwo.SwitchFrame

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {i a : Index n} (p : Data T) (u : SwitchAxis.Axis T i) {x y : L}

open SwitchAxis

def op (r : Fin n) := T.op r + LieCharTwo.scalar k (i r) • Y u

theorem member (r : Fin n) : op u r ∈ envelope k L :=
  (envelope k L).add_mem (T.inside r) ((envelope k L).smul_mem _
    ((envelope k L).add_mem (ad_mem _) (FrameDimension.central T
      (SwitchDiagonal.span T u.c u.add u.C u.diag)).1))

theorem act (r : Fin n) (m : x ∈ T.X a) :
    op u r (F u x) = LieCharTwo.scalar k (a r) • F u x := by
  rw [op,LieDerivation.add_apply,LieDerivation.smul_apply,move u m,
    SwitchAxis.scalar u (T.op r) _ _ (u.wt r) (m r) m,add_assoc,double_zero k,add_zero]

theorem intertwine (r : Fin n) (x : L) : op u r (F u x) = F u (T.op r x) := by
  have t : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun v => op u r (F u v) = F u (T.op r v))
    t ?_ (by simp) ?_
  · intro a v m; rw [act u r m,m r,map_smul]
  intro a b g h; rw [map_add,map_add,map_add,map_add,g,h]

variable [FiniteDimensional k L]

theorem independent : LinearIndependent k (op u) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e
  apply Fintype.linearIndependent_iff.mp T.independent c
  apply LieDerivation.ext
  intro x
  have aux (s : Finset (Fin n)) :
      (∑ j ∈ s, c j • op u j) (F u x) = F u ((∑ j ∈ s, c j • T.op j) x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s m h =>
      rw [Finset.sum_insert m,Finset.sum_insert m,LieDerivation.add_apply,LieDerivation.add_apply,
        LieDerivation.smul_apply,LieDerivation.smul_apply,intertwine,h,map_add,map_smul]
  have g := aux Finset.univ
  rw [e,LieDerivation.zero_apply] at g
  exact (bijective u).1 (g.symm.trans (map_zero _).symm)

def frame : Frame k L n where
  op := op u
  inside := member u
  independent := independent u
  commute r s x := by
    obtain ⟨y,rfl⟩ := (bijective u).2 x
    rw [intertwine,intertwine,intertwine,intertwine,T.commute]
  idem r x := by
    obtain ⟨y,rfl⟩ := (bijective u).2 x
    rw [intertwine,intertwine,T.idem]

theorem weight (a : Index n) : (frame u).X a = (T.X a).map (F u) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := (bijective u).2 x
    refine ⟨y,fun j => (bijective u).1 ?_,rfl⟩
    rw [← intertwine,map_smul]
    exact hx j
  rintro ⟨v,m,rfl⟩ j
  exact act u j m

theorem H : (frame u).H = T.H.map (F u) := weight u 0

include p in
theorem full : (frame u).Full 8 := by
  refine ⟨by decide,fun j nj => ?_⟩
  rw [Frame.mult,weight,← ((T.X j).equivMapOfInjective (F u) (bijective u).1).finrank_eq]
  exact p.full.2 j nj

include p in
theorem self [LieAlgebra.IsSimple k L] : (frame u).SelfCentralizing := by
  have c : u.C ∈ Submodule.span k (Set.range (frame u).op) := by
    apply SwitchDiagonal.span _ u.c u.add
    intro b x m
    rw [weight] at m
    obtain ⟨v,l,rfl⟩ := m; exact new_diag u l
  apply SwitchDiagonal.self
  · rw [FrameDimension.total T p.self]
    refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
    rintro _ ⟨j,rfl⟩
    let V := Submodule.span k (Set.range (frame u).op) ⊔ range (ad k L)
    have m : Y u ∈ V := V.add_mem (Submodule.mem_sup_right ⟨u.v,rfl⟩) (Submodule.mem_sup_left c)
    have z : op u j ∈ V := Submodule.mem_sup_left (Submodule.subset_span ⟨j,rfl⟩)
    have r := V.sub_mem z (V.smul_mem (LieCharTwo.scalar k (i j)) m)
    rwa [op,add_sub_cancel_right] at r
  intro y m
  rw [H] at m
  obtain ⟨v,l,rfl⟩ := m
  apply SwitchDiagonal.span _ (fun b => p.χ b v + u.c b * p.χ i v)
  · intro a b; simp only [p.sum,u.add,add_mul]; ac_rfl
  intro b x m
  rw [weight] at m
  obtain ⟨w,r,rfl⟩ := m
  rw [ad_apply,tor p u r l]

end LieCharTwo.SwitchFrame
