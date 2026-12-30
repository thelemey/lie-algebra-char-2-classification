import Mathlib

namespace LieCharTwo.OddInvolutions

open Module

variable {k V J : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Nontrivial V]

theorem root {c : k} (h : c*c = 1) : c = 1 := by
  have a : (c-1)^2 = 0 := by
    have z : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    rw [sub_sq,pow_two,h,z,zero_mul,zero_mul,sub_zero,one_pow,one_add_one_eq_two,z]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero a)

theorem commute (A B : End k V) (a : A*A = 1) (b : B*B = 1) {c : k}
    (h : A*B*(A*B) = c • (1 : End k V)) : A*B = B*A := by
  have d : A*B*(B*A) = 1 := by rw [← mul_assoc,mul_assoc A,b,mul_one,a]
  have u := congrArg (fun x => x * (B*A)) h
  rw [mul_assoc,d,mul_one,smul_mul_assoc,one_mul] at u
  have v := congrArg (fun x => A*x*A) u
  rw [← mul_assoc,a,one_mul,mul_smul_comm,smul_mul_assoc,mul_assoc A,mul_assoc B,a,mul_one] at v
  have n : A*B ≠ 0 := fun e => zero_ne_one (by rwa [e,zero_mul] at d)
  have g : c*c = 1 := by
    have e : (c*c) • (A*B) = (1 : k) • (A*B) := by rw [← smul_smul,← v,← u,one_smul]
    exact smul_left_injective k n e
  rwa [root g,one_smul] at u

variable (D : J → J → End k V) (one : ∀ j, D j j = 1)
  (mul : ∀ j l m, D j l * D l m = D j m)
  (sq : ∀ j l, ∃ c : k, D j l * D j l = c • (1 : End k V))

omit [CharP k 2] in
include one mul sq in
theorem scale [IsAlgClosed k] (j l : J) : ∃ c : k, c ≠ 0 ∧ (c • D j l)*(c • D j l) = 1 := by
  obtain ⟨r,h⟩ := sq j l
  have nr : r ≠ 0 := by
    intro e
    have a := congrArg (fun x => x * D l j * D l j) h
    rw [e,zero_smul,zero_mul,zero_mul,mul_assoc (D j l),mul,one,mul_one,mul,one] at a
    exact one_ne_zero a
  obtain ⟨c,e⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (by decide : 0 < 2)
  refine ⟨c,fun z => inv_ne_zero nr (by rw [← e,z]; simp),?_⟩
  rw [smul_mul_assoc,mul_smul_comm,h,smul_smul,← pow_two,e,smul_smul,inv_mul_cancel₀ nr,one_smul]

include one mul sq in
theorem normalize [IsAlgClosed k] (o : J) : ∃ c : J → k, (∀ j, c j ≠ 0) ∧ c o = 1 ∧
    (∀ j, (c j • D j o)*(c j • D j o) = 1) ∧
    ∀ j l, (c j • D j o)*(c l • D l o) = (c l • D l o)*(c j • D j o) := by
  choose c n h using fun j => scale D one mul sq j o
  refine ⟨c,n,?_,h,?_⟩
  · have a := h o
    rw [one,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at a
    exact root (smul_left_injective k (one_ne_zero : (1 : End k V) ≠ 0) (a.trans (one_smul k _).symm))
  intro j l
  obtain ⟨r,e⟩ := sq l o
  obtain ⟨s,f⟩ := sq j l
  have a : D j o * D l o = r • D j l := by
    calc
      _ = D j l * (D l o * D l o) := by rw [← mul_assoc,mul]
      _ = _ := by rw [e,mul_smul_comm,mul_one]
  apply commute _ _ (h j) (h l) (c := (c j * (c l * r)) * (c j * (c l * r)) * s)
  have g : (c j • D j o)*(c l • D l o) = (c j * (c l * r)) • D j l := by
    rw [smul_mul_assoc,mul_smul_comm,a,smul_smul (c l),smul_smul]
  rw [g,smul_mul_assoc,mul_smul_comm,f,smul_smul,smul_smul]

end LieCharTwo.OddInvolutions
