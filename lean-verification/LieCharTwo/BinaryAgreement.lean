import LieCharTwo.PencilTable

namespace LieCharTwo.BinaryAgreement

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] (f g : V → k)

def Hit (a : V) (t : k) := (g a + t * f a)^2 = g a + t * f a

variable {a b c : V} {s t : k}

theorem difference (u : Hit f g a s) (v : Hit f g a t) (h : s ≠ t) (d : f a ≠ 0) :
    (s - t) * f a = 1 := by
  let x := g a + s * f a
  let y := g a + t * f a
  have z : x - y = (s-t)*f a := by unfold x y; ring
  have n : x-y ≠ 0 := by rw [z]; exact mul_ne_zero (sub_ne_zero.mpr h) d
  change x^2 = x at u
  change y^2 = y at v
  have e : (x-y)*(x+y) = (x-y)*1 := by linear_combination u - v
  have w := mul_left_cancel₀ n e
  rw [← z,sub_eq_add_neg,show -y = y from PencilTable.minus y,w]

theorem unique (u : Hit f g a s) (v : Hit f g a t) (l : Hit f g b s) (m : Hit f g b t)
    (x : f a ≠ 0) (y : f b ≠ 0) (z : f a ≠ f b) : s = t := by
  by_contra h
  exact z (mul_left_cancel₀ (sub_ne_zero.mpr h)
    ((difference f g u v h x).trans (difference f g l m h y).symm))

theorem second (u : Hit f g a t) (x : f a ≠ 0) (m : ¬Hit f g c t)
    (w : ∃ s, Hit f g a s ∧ Hit f g c s) : Hit f g c (t + (f a)⁻¹) := by
  obtain ⟨s,r,l⟩ := w
  have h : s ≠ t := fun e => m (e ▸ l)
  have e : s - t = (f a)⁻¹ := by
    apply mul_right_cancel₀ x
    rw [difference f g r u h x,inv_mul_cancel₀ x]
  rwa [add_comm,← e,sub_add_cancel]

variable (pair : ∀ a b, ∃ t, Hit f g a t ∧ Hit f g b t)

include pair in
theorem exceptional (u : Hit f g a t) (v : Hit f g b t) (x : f a ≠ 0) (y : f b ≠ 0)
    (z : f a ≠ f b) (m : ¬ Hit f g c t) :
    ((t + (f a)⁻¹) - (t + (f b)⁻¹)) * f c = 1 := by
  have n : f c ≠ 0 := by
    intro w
    obtain ⟨s,r,_⟩ := pair c a
    apply m
    simpa only [Hit,w,mul_zero,add_zero] using r
  exact difference f g (second f g u x m (pair a c)) (second f g v y m (pair b c))
    (fun e => z (inv_injective (add_left_cancel e))) n

variable (addf : ∀ a b, f (a+b) = f a + f b) (addg : ∀ a b, g (a+b) = g a + g b)

/-- A bad index would have the same f-value as its translate by a. -/
include addf addg pair in
theorem common (x : f a ≠ 0) (y : f b ≠ 0) (z : f a ≠ f b) :
    ∃! t, ∀ c, Hit f g c t := by
  obtain ⟨t,u,v⟩ := pair a b
  refine ⟨t,fun c => ?_,fun s r => unique f g (r a) u (r b) v x y z⟩
  by_contra h
  have m : ¬ Hit f g (c+a) t := by
    intro r
    have d := u
    unfold Hit at d r
    rw [addf,addg,mul_add,add_add_add_comm,CharTwo.add_sq,d] at r
    exact h (add_right_cancel r)
  have e := exceptional f g pair u v x y z h
  have w := exceptional f g pair u v x y z m
  have d : (t + (f a)⁻¹) - (t + (f b)⁻¹) ≠ 0 := fun l => z (inv_injective (add_left_cancel (sub_eq_zero.mp l)))
  have l := mul_left_cancel₀ d (w.trans e.symm)
  rw [addf] at l
  exact x (add_left_cancel (l.trans (add_zero _).symm))

end LieCharTwo.BinaryAgreement
