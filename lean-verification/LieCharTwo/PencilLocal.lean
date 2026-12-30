import LieCharTwo.PencilEdges

namespace LieCharTwo.PencilLocal

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l r : I}

open scoped Classical

noncomputable def axis (i j : I) :=
  if h : Pair i j then N p i j (Classical.choose (basis i j h)) else 0

theorem axis_eq (g : PencilLabels.Free i j l) : axis p i j = N p i j l := by
  rw [axis,dite_eq_left (first g)]
  exact external p (Classical.choose_spec (basis i j (first g))) g

theorem other : ∀ i : I, i ≠ 0 → ∃ j, Pair i j := by
  unfold Pair
  decide

noncomputable def pick (i : I) := if h : i ≠ 0 then (other i h).choose else 0

theorem picked (hi : i ≠ 0) : Pair i (pick i) := by
  rw [pick,dite_eq_left hi]
  exact (other i hi).choose_spec

noncomputable def mainOp (i : I) := axis p i (pick i)

noncomputable def M (i : I) := mainOp p i ^ 2

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

theorem fourth (ij : Pair i j) : axis p i j ^ 4 = 0 := by
  obtain ⟨l,g⟩ := basis i j ij
  rw [axis_eq p g,part_eq p ij]
  exact (PencilPart.eight T g (d i ij.1) (p.label _ _ _ ij) _).1

theorem powers (ij : Pair i j) : axis p i j ^ 2 = M p i ∧
    axis p i j ^ 3 = mainOp p i * M p i := by
  obtain ⟨l,g⟩ := basis i j ij
  obtain ⟨r,h⟩ := basis _ _ (picked ij.1)
  unfold M mainOp
  rw [axis_eq p g,axis_eq p h,← pow_succ']
  exact fixed p h g (d i ij.1)

theorem vanish (hi : i ≠ 0) : M p i * M p i = 0 := by
  unfold M mainOp
  rw [← pow_add]
  exact fourth p d (picked hi)

theorem change (g : PencilLabels.Free i j l) (x : W i) :
    axis p i l x = axis p i j x + PencilEdges.u p i j l • M p i x +
      (PencilEdges.u p i j l)^2 • mainOp p i (M p i x) := by
  have h := (permute _ _ _ g).1
  obtain ⟨u,t,r⟩ := transition p g h
  rw [r g,← axis_eq p g,← axis_eq p h] at t
  have e := PencilTransition.expansion t (fourth p d (first g)) x
  rw [(powers p d (first g)).1,(powers p d (first g)).2] at e
  exact e

theorem agree (ij : Pair i j) (x : W i) (hx : M p i x = 0) :
    axis p i j x = mainOp p i x := by
  obtain ⟨l,g⟩ := basis i j ij
  have h := picked ij.1
  obtain ⟨r,f⟩ := basis _ _ h
  obtain ⟨u,t,_⟩ := transition p f g
  rw [← axis_eq p f,← axis_eq p g] at t
  have e := PencilTransition.expansion t (fourth p d h) x
  rw [(powers p d h).1,(powers p d h).2,mul_apply_eq_comp,hx,map_zero,smul_zero,
      smul_zero,add_zero,add_zero] at e
  exact e

omit d

/-- Extend operators to write bracket identities in L. Only values on W i are used. -/
noncomputable def act (i j : I) :=
  (LinearMap.exists_extend ((W i).subtype ∘ₗ axis p i j)).choose

noncomputable def D (i : I) := act p i (pick i)

noncomputable def Q (i : I) := D p i ∘ₗ D p i

omit [IsAlgClosed k] in
theorem act_val (j : I) (x : W i) : act p i j (x : L) = axis p i j x :=
  DFunLike.congr_fun (LinearMap.exists_extend ((W i).subtype ∘ₗ axis p i j)).choose_spec x

omit [IsAlgClosed k] in
theorem D_val (x : W i) : D p i (x : L) = mainOp p i x := act_val p _ x

omit [IsAlgClosed k] in
theorem Q_val (x : W i) : Q p i (x : L) = M p i x := by
  rw [Q,LinearMap.comp_apply,D_val,D_val,M,sq,mul_apply_eq_comp]

variable {x y : L}

omit [IsAlgClosed k] in
theorem plane (ij : Pair i j) (hx : x ∈ W i) (hy : y ∈ W j) :
    act p (i+j) i ⁅x,y⁆ = ⁅act p i j x,y⁆ + ⁅x,act p j i y⁆ := by
  obtain ⟨l,g⟩ := basis i j ij
  have t := PencilNormal.rule p g ⟨x,hx⟩ ⟨y,hy⟩
  rw [← axis_eq p g,← axis_eq p (permute _ _ _ g).2.1,← axis_eq p (permute _ _ _ g).2.2] at t
  simpa only [Submodule.coe_add,PencilTable.mul,LinearMap.mk₂_apply,← act_val] using
    congrArg Subtype.val t

include d

theorem shift (g : PencilLabels.Free i j l) (hx : x ∈ W i) :
    act p i l x = act p i j x + PencilEdges.u p i j l • Q p i x +
      (PencilEdges.u p i j l)^2 • D p i (Q p i x) := by
  have t := congrArg Subtype.val (change p d g ⟨x,hx⟩)
  simpa only [← act_val,← Q_val,← D_val,Submodule.coe_add,Submodule.coe_smul_of_tower] using t

theorem onK (ij : Pair i j) (hx : x ∈ W i) (z : Q p i x = 0) : act p i j x = D p i x := by
  have h : M p i ⟨x,hx⟩ = 0 := Subtype.ext ((Q_val p ⟨x,hx⟩).symm.trans z)
  exact (act_val p j ⟨x,hx⟩).trans ((congrArg Subtype.val (agree p d ij _ h)).trans
    (D_val p ⟨x,hx⟩).symm)

theorem derive (ij : Pair i j) (hx : x ∈ W i) (hy : y ∈ W j) :
    Q p (i+j) ⁅x,y⁆ = ⁅Q p i x,y⁆ + ⁅x,Q p j y⁆ := by
  obtain ⟨l,g⟩ := basis i j ij
  have t := PencilNormal.square_rule p g ⟨x,hx⟩ ⟨y,hy⟩
  rw [← axis_eq p g,← axis_eq p (permute _ _ _ g).2.1,← axis_eq p (permute _ _ _ g).2.2,
    (powers p d ij).1,(powers p d (PencilTwist.flip ij)).1,(powers p d (line ij rfl).2.1).1] at t
  simpa only [Submodule.coe_add,PencilTable.mul,LinearMap.mk₂_apply,← Q_val] using congrArg Subtype.val t

end LieCharTwo.PencilLocal
