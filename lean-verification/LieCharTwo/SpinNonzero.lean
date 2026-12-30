import LieCharTwo.SpinPlane

namespace LieCharTwo.SpinNonzero

open Module LinearMap SpinPlane

variable {k X Y Z : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {N : End k X} {D : End k Y} {E : End k Z} {B : LinearMap.BilinForm k X} (p : Plane N D E B)

include p in
theorem nonzero [FiniteDimensional k X] [Nontrivial Y] (nd : B.Nondegenerate)
    (sym : ∀ a b, B a b = B b a) (rk : finrank k (range N) = 4) (nil : N^2 = 0) : D ≠ 0 := by
  intro z
  subst D
  have zero (a b : range N) (y : Y) : p.V a.val (p.U b.val y) = 0 := by
    obtain ⟨_,u,rfl⟩ := a
    obtain ⟨_,v,rfl⟩ := b
    have t := p.dv (N u) (p.U v y)
    have e : N (N u) = 0 := DFunLike.congr_fun nil u
    rw [LinearMap.zero_apply,e,map_zero,LinearMap.zero_apply,zero_add,p.du,LinearMap.zero_apply,map_zero,add_zero] at t
    exact t.symm
  obtain ⟨r,s,pair⟩ := dual nd sym rk
  obtain ⟨y,ny⟩ := exists_ne (0 : Y)
  obtain ⟨w,nw,k0,k1⟩ : ∃ w : Y, w ≠ 0 ∧ p.U (r 0).val w = 0 ∧ p.U (r 1).val w = 0 := by
    by_cases h : ∀ a : range N, p.U a.val y = 0
    · exact ⟨y,ny,h _,h _⟩
    push Not at h
    obtain ⟨a,ha⟩ := h
    have u (i : Fin 4) := p.right (r i).val (s 2) (p.U a.val y)
    simp only [zero,map_zero,add_zero,pair] at u
    refine ⟨p.V (s 2) (p.U a.val y),?_,by simpa using u 0,by simpa using u 1⟩
    intro e
    have t := u 2
    simp [e] at t
    exact ha t.symm
  have h (i j : Fin 4) := p.left (r i).val (s j) w
  have a := h 0 1
  have d := h 1 1
  simp [k0,k1,pair] at a d
  have t := p.right (r 0).val (s 0) (p.U (s 1) w)
  rw [a,map_zero,add_zero,pair,ite_eq_left rfl,one_smul] at t
  exact nw (d.symm.trans (by rw [← t,zero]))

end LieCharTwo.SpinNonzero
