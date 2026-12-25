import LieCharTwo.Hurwitz

namespace LieCharTwo.Polar
open Module LinearMap
variable {k X Y Z : Type*} [Field k]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  (P : Polar k X) (Q : Polar k Y) (R : Polar k Z)

theorem one [IsAlgClosed k] (h : 0 < finrank k X) : ∃ x, P.q x = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, P.q x ≠ 0 := by
    by_contra! e
    have g : ∀ x : X, x = 0 := by
      intro x; apply P.nd; intro y
      have t := P.add x y
      simpa [e] using t.symm
    have := Module.finrank_pos_iff.mp h
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    exact hx (g x)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (P.q x)⁻¹ (n := 2) (by decide)
  exact ⟨c • x,by rw [P.scale,hc,inv_mul_cancel₀ hx]⟩

omit [FiniteDimensional k X] [FiniteDimensional k Y] in
theorem preserve (f : X →ₗ[k] Y) (h : ∀ x, Q.q (f x) = P.q x) (x y : X) :
    Q.b (f x) (f y) = P.b x y := by
  have t := h (x+y)
  rw [map_add,Q.add,h,h,P.add] at t; exact add_left_cancel t

theorem isotope [IsAlgClosed k] (f : X →ₗ[k] Y →ₗ[k] Z) (p : 0 < finrank k Z)
    (dx : finrank k X = finrank k Z) (dy : finrank k Y = finrank k Z)
    (comp : ∀ x y, R.q (f x y) = P.q x * Q.q y) :
    ∃ (A : Hurwitz k Z) (l : Z ≃ₗ[k] X) (r : Z ≃ₗ[k] Y), A.b = R.b ∧
      (∀ x y, P.b (l x) (l y) = A.b x y) ∧ (∀ x y, Q.b (r x) (r y) = A.b x y) ∧
      ∀ x y, f (l x) (r y) = A.m x y := by
  obtain ⟨u,hu⟩ := P.one (dx.symm ▸ p)
  obtain ⟨v,hv⟩ := Q.one (dy.symm ▸ p)
  have t (x : X) : R.q (f.flip v x) = P.q x := by rw [flip_apply,comp,hv,mul_one]
  have s (y : Y) : R.q (f u y) = Q.q y := by rw [comp,hu,one_mul]
  obtain ⟨l,hl⟩ := P.iso R _ dx t
  obtain ⟨r,hr⟩ := Q.iso R _ dy s
  let m : Z →ₗ[k] Z →ₗ[k] Z := (LinearMap.lcomp k Z r.symm.toLinearMap) ∘ₗ f ∘ₗ l.symm.toLinearMap
  have ev (x y : Z) : m x y = f (l.symm x) (r.symm y) := rfl
  have lc (x : X) : l x = f x v := hl x
  have ll (x : Z) : R.q x = P.q (l.symm x) := by rw [← t,← hl,l.apply_symm_apply]
  have rr (x : Z) : R.q x = Q.q (r.symm x) := by rw [← s,← hr,r.apply_symm_apply]
  let A : Hurwitz k Z := {
    toPolar := R
    m := m
    o := f u v
    unit := by rw [comp,hu,hv,one_mul]
    left := fun x => by rw [ev,← lc,l.symm_apply_apply,← hr,r.apply_symm_apply]
    right := fun x => by rw [ev,← hr,r.symm_apply_apply,← lc,l.apply_symm_apply]
    comp := fun x y => by rw [ev,comp,← ll,← rr] }
  exact ⟨A,l.symm,r.symm,rfl,R.preserve P _ (fun x => (ll x).symm),
    R.preserve Q _ (fun x => (rr x).symm),fun _ _ => rfl⟩

end LieCharTwo.Polar
