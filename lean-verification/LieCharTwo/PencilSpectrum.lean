import Mathlib

namespace LieCharTwo.PencilSpectrum

open Finset Polynomial

variable {k : Type*} [Field k] [CharP k 2] [DecidableEq k]

/-- Closure under the three translations supplied by a plane of weights. -/
def Plane (A B C : Finset k) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, a+b ∈ C) ∧ (∀ b ∈ B, ∀ c ∈ C, b+c ∈ A) ∧
  (∀ c ∈ C, ∀ a ∈ A, c+a ∈ B)

def Coset (A : Finset k) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y+z ∈ A

variable {A B D : Finset k}

omit [DecidableEq k] in
theorem coset (h : Plane A B D) (hb : B.Nonempty) : Coset A := by
  obtain ⟨b,hb⟩ := hb
  intro x hx y hy z hz
  have t := h.2.1 _ (h.2.2 _ (h.1 x hx b hb) y hy) _ (h.1 z hz b hb)
  rwa [show x+b+y+(z+b) = x+y+z by
    rw [show x+b+y+(z+b) = x+y+z+(b+b) by ring,CharTwo.add_self_eq_zero,add_zero]] at t

/-- Punctured product of differences, constant on a coset. -/
def gap (A : Finset k) (x : k) := ∏ y ∈ A.erase x, (x+y)

theorem nonzero (A : Finset k) (x : k) : gap A x ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun y hy e => ?_
  exact (mem_erase.mp hy).1 (CharTwo.add_eq_zero.mp e).symm

theorem invariant (h : Coset A) {x z : k} (hx : x ∈ A) (hz : z ∈ A) : gap A x = gap A z := by
  have tr {u v : k} (hu : u ∈ A) (hv : v ∈ A) (y : k) (hy : y ∈ A.erase u) :
      v+(u+y) ∈ A.erase v := by
    refine mem_erase.mpr ⟨?_,by rw [← add_assoc]; exact h v hv u hu y (mem_erase.mp hy).2⟩
    intro e
    exact (mem_erase.mp hy).1 (CharTwo.add_eq_zero.mp (add_eq_left.mp e)).symm
  have twice (a b y : k) : a+(b+(b+(a+y))) = y := by
    rw [← add_assoc b,CharTwo.add_self_eq_zero,zero_add,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  exact prod_nbij' (fun y => z+(x+y)) (fun y => x+(z+y)) (tr hx hz) (tr hz hx)
    (fun y _ => twice x z y) (fun y _ => twice z x y)
    (fun y _ => by rw [← add_assoc z,CharTwo.add_self_eq_zero,zero_add])

omit [CharP k 2] in
/-- Inverting all eigenvalues rescales the punctured product by a power of x. -/
theorem invert (nz : 0 ∉ A) (large : 2 ≤ A.card) {x : k} (hx : x ∈ A) :
    gap A x = gap (A.image Inv.inv) x⁻¹ * (x^(A.card-2) * ∏ y ∈ A, y) := by
  have ne {u : k} (hu : u ∈ A) : u ≠ 0 := by rintro rfl; exact nz hu
  have e : (∏ y ∈ A.erase x, (x*y)) = x^(A.card-2) * ∏ y ∈ A, y := by
    rw [prod_mul_distrib,prod_const,card_erase_of_mem hx,
      show A.card - 1 = A.card - 2 + 1 by omega,pow_succ,mul_assoc,mul_prod_erase _ (fun y => y) hx]
  unfold gap
  rw [← image_erase inv_injective,prod_image inv_injective.injOn,← e,← prod_mul_distrib]
  refine prod_congr rfl fun y hy => ?_
  have nx := ne hx
  have ny := ne (mem_erase.mp hy).2
  field_simp
  ring

/-- Note 206, §2. Two additive cosets related by inversion have at most two points. -/
theorem at_most_two (nz : 0 ∉ A) (h : Coset A) (hi : Coset (A.image Inv.inv)) :
    A.card ≤ 2 := by
  by_contra! large
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
  have equal (x : k) (hx : x ∈ A) : x^(A.card-2) = z^(A.card-2) := by
    have g := invariant h hx hz
    rw [invert nz large.le hx,invert nz large.le hz,
      invariant hi (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)] at g
    apply mul_right_cancel₀ (show (∏ y ∈ A, y) ≠ 0 from prod_ne_zero_iff.mpr (by
      intro y hy; rintro rfl; exact nz hy))
    exact mul_left_cancel₀ (nonzero _ _) g
  have e : (X : k[X])^(A.card-2) = C (z^(A.card-2)) := by
    apply eq_of_degrees_lt_of_eval_finset_eq A
    · rw [degree_X_pow]; exact_mod_cast (show A.card-2 < A.card by omega)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (show 0 < A.card by omega))
    · intro x hx; simp [equal x hx]
  have t := congrArg natDegree e
  rw [natDegree_X_pow,natDegree_C] at t
  omega

theorem bound {E F : Finset k} (nz : 0 ∉ A) (p : Plane A B D)
    (q : Plane (A.image Inv.inv) E F) (hb : B.Nonempty) (he : E.Nonempty) : A.card ≤ 2 :=
  at_most_two nz (coset p hb) (coset q he)

end LieCharTwo.PencilSpectrum
