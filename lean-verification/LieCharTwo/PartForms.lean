import LieCharTwo.PlaneCharacter
import LieCharTwo.ProportionalForms

namespace LieCharTwo.PartForms

open Module LinearMap FanoDirections FullEight DualAxes PlaneParity PlaneCharacter ProportionalForms

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p)

theorem orthogonal {x y : L} (m : x ∈ plus z) (n : y ∈ minus z) : WeightForm.form z x y = 0 := by
  refine Submodule.iSup_induction (fun i : {i // inside z i} => T.X i.val)
    (motive := fun v => WeightForm.form z v y = 0) m ?_ (by simp) ?_
  · intro i v hv
    refine Submodule.iSup_induction (fun j : {j // ¬inside z j} => T.X j.val)
      (motive := fun w => WeightForm.form z v w = 0) n ?_ (by simp) ?_
    · intro j w hw
      exact WeightForm.orthogonal z (fun e : i.val = j.val => j.property (e ▸ i.property)) hv hw
    intro w u a b; rw [map_add,a,b,add_zero]
  intro v u a b; rw [map_add,LinearMap.add_apply,a,b,add_zero]

noncomputable def restrictForm (B : LinearMap.BilinForm k L) (S : Submodule k L) :
    LinearMap.BilinForm k S :=
  LinearMap.mk₂ k (fun x y : S => B x y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

noncomputable def upper : LinearMap.BilinForm k (alg z) :=
  restrictForm (WeightForm.form z) (plus z)

noncomputable def lower : LinearMap.BilinForm k (minus z) :=
  restrictForm (WeightForm.form z) (minus z)

variable [FiniteDimensional k L]

theorem regular {S W : Submodule k L} (full : IsCompl S W)
    (orth : ∀ x ∈ S, ∀ y ∈ W, WeightForm.form z x y = 0) :
    (restrictForm (WeightForm.form z) S).Nondegenerate := by
  have t (u : S) (h : ∀ v : S, WeightForm.form z u v = 0) : u = 0 := by
    apply Subtype.ext
    apply (WeightForm.regular z).1
    intro y
    have e : y ∈ S ⊔ W := by rw [full.sup_eq_top]; trivial
    obtain ⟨x,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp e
    rw [map_add,show WeightForm.form z u x = 0 from h ⟨x,hx⟩,orth _ u.property _ hw,zero_add]
  constructor
  · intro u h; exact t u h
  intro u h
  exact t u (fun v => (WeightForm.symm z _ _).trans (h v))

theorem nd_upper : (upper z).Nondegenerate :=
  regular z (complement z) (fun _ m _ n => orthogonal z m n)

theorem nd_lower : (lower z).Nondegenerate :=
  regular z (complement z).symm (fun _ m _ n => (WeightForm.symm z _ _).trans (orthogonal z n m))

theorem adj (x y w : L) : WeightForm.form z ⁅x,y⁆ w = WeightForm.form z y ⁅x,w⁆ := by
  rw [← InvariantEight.invariant,← lie_skew y x,map_neg,LinearMap.neg_apply,PencilTable.minus]

theorem even_adj (x y w : alg z) : upper z ⁅x,y⁆ w = upper z y ⁅x,w⁆ := adj z x y w

theorem odd_adj (x : alg z) (u v : minus z) :
    lower z (act z x u) v = lower z u (act z x v) := adj z x u v

def moment (u v : minus z) : alg z := ⟨⁅(u : L),(v : L)⁆,odd z u.property v.property⟩

theorem identity (x : alg z) (u v : minus z) :
    upper z x (moment z u v) = lower z (act z x u) v :=
  (InvariantEight.invariant z (x : L) (u : L) (v : L)).symm

end LieCharTwo.PartForms
