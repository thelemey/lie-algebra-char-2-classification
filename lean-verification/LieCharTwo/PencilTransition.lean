import Mathlib

namespace LieCharTwo.PencilTransition

open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {A B : End k V} {u : k}

/-- The transition (3), written without inverses. Both identities follow by
interchanging the two planes in characteristic two. -/
structure Jump (A B : End k V) (u : k) : Prop where
  forward : ∀ x, B x = A x + u • A (B x)
  reverse : ∀ x, A x = B x + u • B (A x)

theorem flip (h : Jump A B u) : Jump B A u := ⟨h.reverse,h.forward⟩

variable [CharP k 2]

theorem commute (h : Jump A B u) (x : V) : A (B x) = B (A x) := by
  by_cases z : u = 0
  · have eq : B = A := by ext y; simpa [z] using h.forward y
    rw [eq]
  apply smul_right_injective V z
  have t (v : V) : v + v = 0 := by
    rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  have a := congrArg (A x + ·) (h.forward x)
  have b := congrArg (B x + ·) (h.reverse x)
  simp only [← add_assoc,t,zero_add] at a b
  exact a.symm.trans ((add_comm _ _).trans b)

theorem factor (h : Jump A B u) (n : ℕ) (x : V) :
    ∃ y, (B^n) x = (A^n) y ∧ ((A^n) x = 0 → (B^n) x = 0) := by
  have move (n : ℕ) (v : V) : (A^n) (B v) = B ((A^n) v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,commute h]
  induction n generalizing x with
  | zero => exact ⟨x,rfl,fun e => e⟩
  | succ n ih =>
    obtain ⟨y,hy,_⟩ := ih x
    refine ⟨y + u • B y,?_,?_⟩
    · rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hy,h.forward ((A^n) y),
        map_add,map_smul,move,map_add,map_smul]
    · intro z
      rw [pow_succ,mul_apply_eq_comp] at z ⊢
      obtain ⟨_,_,e⟩ := ih (B x)
      apply e
      rw [h.forward x,map_add,map_smul,commute h x,move,z,map_zero,smul_zero,add_zero]

theorem powers (h : Jump A B u) (n : ℕ) :
    ker (A^n) = ker (B^n) ∧ range (A^n) = range (B^n) := by
  have ksub {P Q : End k V} (g : Jump P Q u) : ker (P^n) ≤ ker (Q^n) := by
    intro x hx
    exact (factor g n x).choose_spec.2 hx
  have rsub {P Q : End k V} (g : Jump P Q u) : range (Q^n) ≤ range (P^n) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,_⟩ := factor g n x
    exact ⟨y,hy.symm⟩
  exact ⟨le_antisymm (ksub h) (ksub (flip h)),le_antisymm (rsub (flip h)) (rsub h)⟩

omit [CharP k 2] in
/-- Expansion in the three possible nonzero powers. -/
theorem expansion (h : Jump A B u) (z : A^4 = 0) (x : V) :
    B x = A x + u • (A^2) x + u^2 • (A^3) x := by
  have t : A (A (A (A (B x)))) = 0 := by
    change (A^4) (B x) = 0
    rw [z,LinearMap.zero_apply]
  change B x = A x + u • A (A x) + u^2 • A (A (A x))
  calc
    B x = A x + u • A (B x) := h.forward _
    _ = A x + u • A (A x) + u^2 • A (A (B x)) := by
      conv_lhs => rw [h.forward x,map_add,map_smul,smul_add,smul_smul]
      rw [sq,add_assoc]
    _ = _ := by
      have e : A (A (B x)) = A (A (A x)) + u • A (A (A (B x))) := by
        conv_lhs => rw [h.forward x,map_add,map_smul,map_add,map_smul]
      rw [e]
      have f : A (A (A (B x))) = A (A (A (A x))) := by
        conv_lhs => rw [h.forward x,map_add,map_smul,map_add,map_smul,map_add,map_smul,t,smul_zero,add_zero]
      rw [f,show A (A (A (A x))) = 0 from DFunLike.congr_fun z x,smul_zero,add_zero]

theorem stable (h : Jump A B u) (z : A^4 = 0) : B^2 = A^2 ∧ B^3 = A^3 := by
  have zero (x : V) : A (A (B (B x))) = 0 := by
    have g : (B^2) x ∈ range (A^2) := (powers h 2).2.symm ▸ (show (B^2) x ∈ range (B^2) from ⟨x,rfl⟩)
    obtain ⟨y,hy⟩ := g
    change (A^2) ((B^2) x) = 0
    rw [← hy,← mul_apply_eq_comp,← pow_add,show (2:ℕ)+2 = 4 by rfl,z,LinearMap.zero_apply]
  have two : B^2 = A^2 := by
    ext x
    change B (B x) = A (A x)
    have e : A (B (B x)) = A (A (B x)) := by
      rw [h.forward (B x),map_add,map_smul,zero,smul_zero,add_zero]
    rw [h.forward (B x),e]
    have f : A (B x) = A (A x) + u • A (A (B x)) := by
      conv_lhs => rw [h.forward x,map_add,map_smul]
    conv_lhs => lhs; rw [f]
    rw [add_assoc,← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul,add_zero]
  refine ⟨two,?_⟩
  ext x
  rw [show (3:ℕ) = 2+1 by rfl,pow_succ B 2,pow_succ A 2,two,mul_apply_eq_comp,mul_apply_eq_comp]
  have e : A (A (A (B x))) = 0 := by
    apply show B ((A^3) x) = 0 → _ from fun t => by
      change B (A (A (A x))) = 0 at t
      rwa [commute h x,commute h,commute h]
    have t : (A^3) x ∈ ker (A^1) := by
      change (A^4) x = 0
      rw [z,LinearMap.zero_apply]
    rw [(powers h 1).1,pow_one] at t
    exact t
  change A (A (B x)) = A (A (A x))
  rw [h.forward x,map_add,map_smul,map_add,map_smul,e,smul_zero,add_zero]

/-- In coordinates a = β(i,j), b = β(i,l), the normalized operator is
  a² D + ab I. Exchanging the neighbors replaces D by its inverse. -/
def normalized (a b : k) (D : End k V) := a^2 • D + (a*b) • (1 : End k V)

theorem swap_rule (D E : End k V) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (inv : ∀ x, D (E x) = x) (x : V) : normalized b a E x =
      normalized a b D x + (a*b)⁻¹ • normalized a b D (normalized b a E x) := by
  have t (v : V) : v + v = 0 := by
    rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  apply smul_right_injective V (mul_ne_zero ha hb)
  dsimp only
  rw [smul_add,smul_inv_smul₀ (mul_ne_zero ha hb)]
  simp only [normalized,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,inv]
  have g := t ((a*b*a^2) • D x + (a*b)^2 • x)
  linear_combination (norm := module) -g

theorem swap (D E : End k V) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (inv : ∀ x, D (E x) = x) (rev : ∀ x, E (D x) = x) :
    Jump (normalized a b D) (normalized b a E) (a*b)⁻¹ := by
  refine ⟨swap_rule D E a b ha hb inv,?_⟩
  rw [mul_comm a b]
  exact swap_rule E D b a hb ha rev

end LieCharTwo.PencilTransition
