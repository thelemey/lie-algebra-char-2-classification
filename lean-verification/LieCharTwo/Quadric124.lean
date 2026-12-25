import Mathlib

namespace LieCharTwo.Quadric124

open Polynomial

variable {R : Type*} [CommRing R]

/-- Note 220 (1), with X standing for the last coordinate. -/
noncomputable def lower (w : R) (z : Fin 11 → R) :=
  (w+w^2)*z 6^2 + w^2*z 1*z 6 +
  (1+w+w^2)*(z 2*z 4+z 3*z 5) + (1+w^2)*(z 7*z 9+z 8*z 10) +
  w^2*(z 2*z 9+z 3*z 10+z 4*z 7+z 5*z 8)

noncomputable def quad (w : R) (z : Fin 11 → R) : R[X] :=
  X^2 + C ((1+w)*(z 0+z 1))*X + C (lower w z)

variable [Nontrivial R]

omit [Nontrivial R] in
theorem quad_monic (w : R) (z : Fin 11 → R) : (quad w z).Monic := by
  rw [quad,add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem quad_degree (w : R) (z : Fin 11 → R) : (quad w z).natDegree = 2 := by
  unfold quad
  compute_degree!

omit [Nontrivial R] in
theorem residue (p q : R[X]) : q ∣ p - p %ₘ q := by
  exact ⟨p /ₘ q,by rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]⟩

theorem normal (w : R) (z : Fin 11 → R) (p : R[X]) :
    ∃! r : R[X], r.natDegree < 2 ∧ quad w z ∣ p-r := by
  have t := quad_monic w z
  have d := quad_degree w z
  have ne : quad w z ≠ 1 := by intro h; simp [h] at d
  refine ⟨p %ₘ quad w z,⟨d ▸ natDegree_modByMonic_lt p t ne,?_⟩,?_⟩
  · exact residue p _
  rintro r ⟨a,b⟩
  have u : r.degree < (quad w z).degree := by
    rw [degree_eq_natDegree t.ne_zero,d]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast a)
  exact ((modByMonic_eq_of_dvd_sub t b).trans ((modByMonic_eq_self_iff t).mpr u)).symm

omit [Nontrivial R] in
theorem eval_normal (w : R) (z : Fin 11 → R) (p : R[X]) {x : R} (h : (quad w z).eval x = 0) :
    (p %ₘ quad w z).eval x = p.eval x := by
  obtain ⟨v,hv⟩ := residue p (quad w z)
  have e := congrArg (Polynomial.eval x) hv
  simp only [eval_sub,eval_mul,h,zero_mul] at e
  exact (sub_eq_zero.mp e).symm

variable [CharP R 2]

omit [Nontrivial R] in
theorem square_rule (w : R) (z : Fin 11 → R) :
    quad w z ∣ X^2 - (C ((1+w)*(z 0+z 1))*X + C (lower w z)) := by
  rw [sub_eq_add_neg,CharTwo.neg_eq,← add_assoc]
  exact dvd_refl _

omit [Nontrivial R] in
theorem reduce_power (w : R) (z : Fin 11 → R) (p : R[X]) (i : ℕ) :
    (p*X^(i+2)) %ₘ quad w z =
      (p*X^i*(C ((1+w)*(z 0+z 1))*X + C (lower w z))) %ₘ quad w z := by
  apply modByMonic_eq_of_dvd_sub (quad_monic w z)
  rw [pow_add,← mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (square_rule w z) _

variable {K : Type*} [Field K]

/-- The diagonal span in (3), in coordinates t, a, b, c. -/
def diag (w x y : K) : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := ![v 0,v 1,w*v 1+x*v 2,w^2*v 1+y*v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

theorem diag_mem [CharP K 2] (w x y : K) (u : Fin 4 → K) :
    u ∈ LinearMap.range (diag w x y) ↔
      ∃ c, u 2+w*u 1 = x*c ∧ u 3+w^2*u 1 = y*c := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v 2,?_,?_⟩ <;> simp [diag,add_right_comm,CharTwo.add_self_eq_zero]
  · rintro ⟨c,h,g⟩
    refine ⟨![u 0,u 1,c],?_⟩
    ext i
    fin_cases i <;> simp [diag,← h,← g] <;> rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]

theorem diag_three (w x y : K) (h : ¬(x = 0 ∧ y = 0)) :
    Module.finrank K (LinearMap.range (diag w x y)) = 3 := by
  have hi : Function.Injective (diag w x y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have g (i : Fin 4) := congrFun hv i
    have h0 : v 0 = 0 := g 0
    have h1 : v 1 = 0 := g 1
    have h2 := g 2
    have h3 := g 3
    simp [diag,h1] at h2 h3
    ext i; fin_cases i <;> simp [h0,h1]; tauto
  rw [LinearMap.finrank_range_of_inj hi]
  simp

theorem diag_two (w : K) : Module.finrank K (LinearMap.range (diag w 0 0)) = 2 := by
  let f : (Fin 2 → K) →ₗ[K] (Fin 4 → K) := {
    toFun := fun v => ![v 0,v 1,w*v 1,w^2*v 1]
    map_add' := by intro u v; ext i; fin_cases i <;> simp [mul_add]
    map_smul' := by intro c v; ext i; fin_cases i <;> simp <;> ring }
  have t : LinearMap.range (diag w 0 0) = LinearMap.range f := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨![v 0,v 1],?_⟩
      ext i; fin_cases i <;> simp [f,diag]
    · rintro ⟨v,rfl⟩
      refine ⟨![v 0,v 1,0],?_⟩
      ext i; fin_cases i <;> simp [f,diag]
  have h : Function.Injective f := by
    intro u v e
    ext i; fin_cases i
    · exact congrFun e 0
    · exact congrFun e 1
  rw [t,LinearMap.finrank_range_of_inj h]
  simp

/-- The diagonal space (3) and fifteen eight-dimensional weight spaces. -/
abbrev Space (w x y : K) := LinearMap.range (diag w x y) × (Fin 15 → Fin 8 → K)

theorem dimensions [DecidableEq K] (w x y : K) :
    Module.finrank K (Space w x y) = if x = 0 ∧ y = 0 then 122 else 123 := by
  unfold Space
  rw [Module.finrank_prod,Module.finrank_pi_fintype K (M := fun _ : Fin 15 => Fin 8 → K)]
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h; rw [diag_two]; simp
  · rename_i h; rw [diag_three w x y h]; simp

theorem complete_point [IsAlgClosed K] (w : K) (z : Fin 11 → K) :
    ∃ x, (quad w z).eval x = 0 := by
  apply IsAlgClosed.exists_root
  rw [degree_eq_natDegree (quad_monic w z).ne_zero,quad_degree]
  norm_num

end LieCharTwo.Quadric124
