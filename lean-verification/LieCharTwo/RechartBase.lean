import LieCharTwo.Rechart

namespace LieCharTwo.RechartBase

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilTwist PencilElimination
  PencilPropagation PencilLocal PencilCoordinates SpecialShift SpecialGrading SpecialPencil 

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

set_option maxHeartbeats 1000000

theorem identify (g : PencilLabels.Free i j l) (D : End k (W i)) (c r : k) (nc : c ≠ 0)
    (n : D ≠ 0) (sq : ∀ x, D (D x) = 0)
    (f : ∀ x y, form W G.χ i l x y = r * form W G.χ i j x y + c * form W G.χ i j (D x) y) :
    p.β i l / p.β i j = r ∧ mainOp p i ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact n (LinearMap.ext h)
  let a := (p.β i j ^ 2)⁻¹
  have na : a ≠ 0 := inv_ne_zero (pow_ne_zero _ (p.nz _ _ (first g)))
  let d := r - p.β i l / p.β i j
  have e : a • mainOp p i (D v) = d • D v := by
    apply sub_eq_zero.mp
    apply (h _ _ (first g)).1
    intro y
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    have t := (CentralRank.pencil G h p g (D v) y).symm.trans (f (D v) y)
    rw [sq,map_zero,LinearMap.zero_apply,mul_zero,add_zero] at t
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      show d = r - p.β i l / p.β i j from rfl,sub_mul,← t,add_sub_cancel_left]
  have z := PencilZero.note207 G h p g
  rw [PencilZero.unique G h p g] at z
  have q : mainOp p i (mainOp p i (D v)) = 0 := DFunLike.congr_fun z (D v)
  have w := congrArg (mainOp p i) e
  rw [map_smul,map_smul,q,smul_zero] at w
  have nd : d = 0 := by
    by_contra ne
    rw [(smul_eq_zero.mp w.symm).resolve_left ne,smul_zero] at e
    exact hv ((smul_eq_zero.mp e.symm).resolve_left ne)
  have he : p.β i l / p.β i j = r := (sub_eq_zero.mp nd).symm
  refine ⟨he,fun u => hv ((h _ _ (first g)).1 _ fun y => ?_)⟩
  have t := (CentralRank.pencil G h p g v y).symm.trans (f v y)
  rw [u,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,mul_zero,he] at t
  exact (mul_eq_zero.mp (add_left_cancel t).symm).resolve_left nc

variable (v : W i) (res : Note208.Result G h p) (hi : i ≠ 0) (b : Coeff G v)
  (z : mainOp p i v = 0) (u : Regular (move b s)) (q : Base (table (move b s) u))

include res hi z in
theorem ratio (g : PencilLabels.Free i j l) : q.β j l / q.β j i = label h p v b j l ∧ mainOp q j ≠ 0 := by
  apply identify u q (permute _ _ _ g).2.1 (op h p s v res hi b j) (p.β i j ^ 2)⁻¹ _
    (inv_ne_zero (pow_ne_zero _ (p.nz _ _ (first g)))) _ (Rechart.square h p s v res hi b z g.2.1)
    (SpecialPencil.pencil h p s v res hi b g)
  intro e
  have a := Rechart.rank h p s v res hi b z g.2.1
  rw [e,LinearMap.range_zero,finrank_bot] at a
  contradiction

include res hi z in
theorem all : Note208.Result (move b s) u q := by
  apply Note208.result _ _ _ (SpecialGrading.internal b s)
  intro j hj
  by_cases a : i = j
  · subst j
    obtain ⟨j,ij⟩ := PencilLocal.other _ hi
    obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
    have n : op h p s v res hi b i ≠ 0 := by
      intro e
      have t := Rechart.rank h p s v res hi b z hi
      rw [e,LinearMap.range_zero,finrank_bot] at t
      contradiction
    refine (identify u q g _ _ (p.β i l / p.β i j)
      (inv_ne_zero (pow_ne_zero 2 (p.nz _ _ ij))) n (Rechart.square h p s v res hi b z hi) ?_).2
    intro x y
    obtain ⟨x,rfl⟩ := (iso b s i).surjective x
    obtain ⟨y,rfl⟩ := (iso b s i).surjective y
    rw [Rechart.transport h p s v res hi b z,SpecialGrading.center,SpecialGrading.center,SpecialGrading.center]
    exact CentralRank.pencil G h p g x y
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ (show Pair i j from ⟨hi,hj,a⟩)
  exact (ratio h p s v res hi b z u q g).2

end LieCharTwo.RechartBase
