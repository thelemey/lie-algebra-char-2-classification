import LieCharTwo.SpinCore

namespace LieCharTwo.CoreComm

open Module LinearMap SpinCore

variable {k V : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (A : Core k V) (d : finrank k V = 32) (C : End k V)

structure Central (A : Core k V) (C : End k V) : Prop where
  f : ∀ x, C (A.F x) = A.F (C x)
  u : ∀ i x, C (A.U i x) = A.U i (C x)
  r : ∀ i x, C (A.R i x) = A.R i (C x)

include d in
theorem zero (h : Central A C) (t : ∀ x, C (A.T x) = A.T (C x)) :
    ∃ c : k, C = c • (1 : End k V) := by
  apply WeylBridge.scalar (WeylBasis.pairs (family A)) d
  · intro i x
    cases i using Fin.cases with
    | zero => exact h.f x
    | succ i => exact h.u i x
  intro i x
  cases i using Fin.cases with
  | zero =>
    change C (A.F (A.T x)) = A.F (A.T (C x))
    rw [h.f,t]
  | succ i =>
    change C (A.F (A.R i x)) = A.F (A.R i (C x))
    rw [h.f,h.r]

include d in
theorem one (h : Central A C) (t : ∀ x, A.T (C x) = C (A.T x) + C x) :
    ∃ c : k, C = c • A.F := by
  have g : Central A (A.F * C) := by
    constructor
    · intro x; simp only [mul_apply_eq_comp,h.f]
    · intro i x; simp only [mul_apply_eq_comp,h.u,A.uf]
    intro i x; simp only [mul_apply_eq_comp,h.r,A.rf]
  have s (x : V) : (A.F * C) (A.T x) = A.T ((A.F * C) x) := by
    simp only [mul_apply_eq_comp,A.tf,t,map_add,add_assoc,PencilElimination.twice (k := k),add_zero]
  obtain ⟨c,r⟩ := zero A d _ g s
  refine ⟨c,LinearMap.ext fun x => ?_⟩
  have a := congrArg A.F (LinearMap.congr_fun r x)
  simpa only [mul_apply_eq_comp,LinearMap.smul_apply,one_apply_eq_self,A.ff,map_smul] using a

include d in
theorem killed (h : Central A C) (t : ∀ x, A.T (C x) = C (A.T x) + C x)
    (D : End k V) (comm : ∀ x, D (A.F x) = A.F (D x))
    (sq : ∀ x, D (D x) = 0) (sq' : ∀ x, (D+C) ((D+C) x) = 0) : C = 0 := by
  obtain ⟨c,e⟩ := one A d C h t
  have f (x : V) : (c*c) • x = 0 := by
    have r := sq' x
    rw [e] at r
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add,sq,zero_add,comm,A.ff] at r
    rwa [← add_assoc,PencilElimination.twice (k := k),zero_add,smul_smul] at r
  letI : Nontrivial V := finrank_pos_iff.mp (by rw [d]; decide : 0 < finrank k V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have z : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp (f x)).resolve_right n)).elim id id
  rw [e,z,zero_smul]

include d in
theorem impossible (h : Central A C)
    (t : (∀ x, C (A.T x) = A.T (C x)) ∨ (∀ x, A.T (C x) = C (A.T x) + C x))
    (H : End k V) (m : ∀ x, H (A.F x) = A.F (H x))
    (w : ∀ x, H (C x) = C (H x) + C x) : C = 0 := by
  have g (x : V) : H (C x) = C (H x) := by
    rcases t with a|a
    · obtain ⟨c,e⟩ := zero A d C h a
      rw [e]; simp
    obtain ⟨c,e⟩ := one A d C h a
    rw [e,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,m]
  apply LinearMap.ext
  intro x
  exact add_left_cancel ((w x).symm.trans ((g x).trans (add_zero _).symm))

end LieCharTwo.CoreComm
