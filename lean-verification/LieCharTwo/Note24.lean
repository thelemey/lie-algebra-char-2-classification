import LieCharTwo.CenterThree

namespace LieCharTwo
open Module LinearMap
variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  (B : LinearMap.BilinForm k V) (S : Submodule k V)

/-- Operator realization of u ∧ v in characteristic two. -/
def biv (u v : V) : End k V := (B u).smulRight v + (B v).smulRight u

omit [CharP k 2] in
theorem biv_apply (u v x : V) : biv B u v x = B u x • v + B v x • u := rfl

/-- The subspace represented by Λ²S. -/
def bivSpan := Submodule.span k {D : End k V | ∃ u ∈ S, ∃ v ∈ S, biv B u v = D}

def altInto : Submodule k (End k V) where
  carrier := {D | (∀ x, D x ∈ S) ∧ ∀ x, B (D x) x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro D E ⟨d,h⟩ ⟨e,g⟩
    refine ⟨fun x => S.add_mem (d x) (e x),?_⟩
    intro x; rw [LinearMap.add_apply,map_add,LinearMap.add_apply,h,g,add_zero]
  smul_mem' := by
    rintro r D ⟨d,h⟩
    refine ⟨fun x => S.smul_mem r (d x),?_⟩
    intro x; rw [LinearMap.smul_apply,map_smul,LinearMap.smul_apply,h,smul_zero]

theorem biv_le : bivSpan B S ≤ altInto B S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  refine ⟨fun x => S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hu),?_⟩
  intro x
  rw [biv_apply,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm,← two_mul,
    show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

variable [FiniteDimensional k V]

theorem altInto_bound (nd : B.Nondegenerate) (ba : B.IsAlt) :
    finrank k (altInto B S) ≤ Fintype.card (Pairs (finrank k S)) := by
  have sym (D : altInto B S) (x y : V) : B (D.val x) y = B (D.val y) x := by
    have h := D.2.2 (x+y)
    rw [map_add D.val,map_add B,LinearMap.add_apply,map_add,map_add,D.2.2 x,D.2.2 y,zero_add,add_zero] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left
      (by rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]))
  exact Frame.Characters.Image.bound (altInto B S).subtype (fun t h => Subtype.ext (LinearMap.ext h))
    nd ba sym (fun t => t.2.2) S (fun t => t.2.1)

omit [CharP k 2] in
theorem dual_test (nd : B.Nondegenerate) (sym : ∀ x y, B x y = B y x) {d : ℕ}
    (e : Module.Basis (Fin d) k S) (i : Fin d) :
    ∃ x : V, ∀ j, B (e j) x = if i = j then 1 else 0 := by
  obtain ⟨f,hf⟩ := (e.coord i).exists_extend
  obtain ⟨x,hx⟩ := (B.toDual nd).surjective f
  refine ⟨x,?_⟩
  intro j
  rw [sym]
  change ((B.toDual nd) x) (e j) = _
  rw [hx,show f (e j) = (e.coord i) (e j) from DFunLike.congr_fun hf (e j),
    e.coord_apply,e.repr_self,Finsupp.single_apply,eq_comm]

omit [CharP k 2] in
theorem biv_lower (nd : B.Nondegenerate) (sym : ∀ x y, B x y = B y x) :
    Fintype.card (Pairs (finrank k S)) ≤ finrank k (bivSpan B S) := by
  let d := finrank k S
  let e := Module.finBasis k S
  choose x hx using dual_test B S nd sym e
  let w (p : Pairs d) : bivSpan B S :=
    ⟨biv B (e p.val.1) (e p.val.2),Submodule.subset_span ⟨_,(e p.val.1).2,_,(e p.val.2).2,rfl⟩⟩
  let test (p : Pairs d) : Module.Dual k (bivSpan B S) :=
    ((B.flip (x p.val.2)).comp (LinearMap.applyₗ (x p.val.1))).domRestrict (bivSpan B S)
  have eval (p q : Pairs d) : test p (w q) = if p = q then 1 else 0 := by
    change B (biv B (e q.val.1) (e q.val.2) (x p.val.1)) (x p.val.2) = _
    rw [biv_apply,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,hx,hx,hx,hx]
    have hp := p.2
    have hq := q.2
    split_ifs <;> simp
    all_goals grind [Subtype.ext,Prod.ext]
  have lin : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (test i) hg
    simpa [map_sum,eval] using h
  exact lin.fintype_card_le_finrank

theorem bivSpan_eq (nd : B.Nondegenerate) (ba : B.IsAlt) (sym : ∀ x y, B x y = B y x) :
    bivSpan B S = altInto B S :=
  Submodule.eq_of_le_of_finrank_le (biv_le B S)
    ((altInto_bound B S nd ba).trans (biv_lower B S nd sym))

omit [CharP k 2] [FiniteDimensional k V] in
theorem biv_comm (D : End k V) (self : ∀ u v, B (D u) v = B u (D v)) (u v x : V) :
    D (biv B u v x) + biv B u v (D x) = biv B (D u) v x + biv B u (D v) x := by
  simp only [biv_apply,map_add,map_smul,self]
  abel

end LieCharTwo

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- Equality in End(X_a), with Λ²U represented by the span of the wedge operators. -/
theorem center_biv (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) :
    C.centralN.map (C.actionN a) = bivSpan (C.B.restrict (T.X a)) (C.U a) := by
  let B := C.B.restrict (T.X a)
  have nd : B.Nondegenerate := C.forms.nd a ha
  have ba : B.IsAlt := C.forms.alt a ha
  have sym : ∀ x y, B x y = B y x := fun x y => C.sym x y
  rw [bivSpan_eq _ _ nd ba sym]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z,hz,rfl⟩
    rw [C.central_eq rank full hn ha three] at hz
    refine ⟨hz,?_⟩
    intro x
    change C.B (C.actionN a z x) x = 0
    rw [C.actionN_val,C.action_alt rank full ha z.val.2 x.2]
  · have inj : Function.Injective ((C.actionN a).domRestrict C.centralN) := by
      intro u v e
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply C.action_faith rank full ha
      intro x
      rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
      exact DFunLike.congr_fun e x
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,
      (C.three_dims rank full hn ha three).2.1]
    exact (altInto_bound B (C.U a) nd ba).trans (by rw [three]; decide)

/-- Note 24, for every root of an eightfold frame. -/
theorem note24 (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0) :
    C.U a ≤ C.perp a ∧ (finrank k (C.U a) = 3 ∨ finrank k (C.U a) = 4) ∧
    (∀ z ∈ C.centralN, ∀ n : C.N, ∀ x : T.X a, C.actionN a z (C.actionN a n x) = 0) ∧
    (finrank k (C.U a) = 3 → finrank k C.N = 6 ∧ C.derivedN = C.centralN ∧
      C.centralN.map (C.actionN a) = bivSpan (C.B.restrict (T.X a)) (C.U a)) := by
  refine ⟨C.U_isotropic rank full hn ha,C.U_dim rank full hn ha,
    fun _ hz => C.central_products_zero rank full hn ha hz,?_⟩
  intro three
  obtain ⟨eq,_,d⟩ := C.three_dims rank full hn ha three
  exact ⟨d,eq,C.center_biv rank full hn ha three⟩

end LieCharTwo.Frame.Characters
