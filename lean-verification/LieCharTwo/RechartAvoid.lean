import LieCharTwo.RechartCoeff

namespace LieCharTwo.RechartAvoid

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilTwist PencilElimination
  PencilPropagation PencilLocal PencilCoordinates SpecialShift SpecialGrading SpecialPencil RechartParam

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

set_option maxHeartbeats 1000000

theorem exceptions {A : Type*} [Finite A] (b : k) (p q : A → k) :
    ∃ S : Set k, S.Finite ∧ ∀ r ∉ S, asq r ≠ 0 ∧ asq r ≠ asq b ∧
      ∀ a, p a ≠ 0 → p a + r * q a ≠ 0 := by
  let T : Set k := {0,1,b,b+1}
  have ft : T.Finite := by simp [T]
  refine ⟨T ∪ Set.range (fun a => p a / q a),ft.union (Set.finite_range _),fun r nr => ?_⟩
  have t : r ∉ T := fun e => nr (Or.inl e)
  simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at t
  refine ⟨RechartParam.nz t.1 t.2.1,fun e => ?_,fun a np h => ?_⟩
  · have g : asq (r+b) = 0 := by rw [RechartParam.sum,e,twice (k := k)]
    have n : r+b ≠ 0 := fun u => t.2.2.1 (add_right_cancel (u.trans (twice (k := k) b).symm))
    have m : r+b ≠ 1 := by
      intro u
      apply t.2.2.2
      suffices r+b = b+1+b from add_right_cancel this
      rw [u,add_right_comm,twice (k := k),zero_add]
    exact RechartParam.nz n m g
  have nq : q a ≠ 0 := by
    intro z; rw [z,mul_zero,add_zero] at h; exact np h
  apply nr
  right
  exact ⟨a,(div_eq_iff nq).mpr ((neg_eq_of_add_eq_zero_right h).symm.trans (PencilTable.minus _)).symm⟩

def slope (b x y : k) := eta b y * x + eta b x * y

theorem affine (b r u v w a : k) (na : a ≠ 0) (nu : u ≠ 0) :
    (w/u + shift b r (v/a) + shift b r (u/a) * (v/u)) * (u/a) =
      w/a + r * slope b (u/a) (v/a) := by
  rw [slope,← cancels]
  field_simp <;> ring

variable (g : PencilLabels.Free i j l) (res : Note208.Result G h p)

include g res in
theorem generic : ∃ S : Set k, S.Finite ∧ ∀ r ∉ S,
    ∃ (v : W i) (b : Coeff G v), mainOp p i v = 0 ∧
      (∀ a d, PencilLabels.Free i a d → label h p v b a d ≠ 0) ∧
      label h p v b j l = p.β j l / p.β i j + r := by
  let X (a : I) := p.β i a / p.β i j
  obtain ⟨S,f,t⟩ := exceptions (X l) (fun u : I × I => p.β u.1 u.2 / p.β i j)
    (fun u => slope (X l) (X u.1) (X u.2))
  refine ⟨S,f,fun r hS => ?_⟩
  obtain ⟨n,d,q⟩ := t r hS
  obtain ⟨v,b,z,c⟩ := RechartCoeff.realize h p g res n d
  refine ⟨v,b,z,fun a e u => ?_,?_⟩
  · obtain ⟨ia,_,ae,_⟩ := PencilEdges.pairs _ _ _ u
    intro x
    have m := q (a,e) (div_ne_zero (p.nz _ _ ae) (p.nz _ _ (first g)))
    apply m
    change p.β a e / p.β i j + r * slope (X l) (X a) (X e) = 0
    rw [label,c,c] at x
    exact (affine (X l) r (p.β i a) (p.β i e) (p.β a e) (p.β i j) (p.nz _ _ (first g)) (p.nz _ _ ia)).symm.trans
      (by rw [x,zero_mul])
  rw [label,c,c,div_self (p.nz _ _ (first g)),add_assoc,RechartParam.read (RechartCoeff.denom h p g)]

end LieCharTwo.RechartAvoid
