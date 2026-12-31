import LieCharTwo.Frame
import LieCharTwo.FanoDirections
import LieCharTwo.PencilElimination

namespace LieCharTwo.BinaryDiagonal

open FanoDirections Module LinearMap

def bit (i : Fin 3) : I := Pi.single i 1

theorem nz : ∀ i, bit i ≠ 0 := by decide

theorem rest : ∀ i : Fin 3, ∃ j l, i ≠ j ∧ i ≠ l ∧ bit j ≠ bit i ∧
    bit i + bit l ≠ 0 ∧ bit j ≠ bit i + bit l ∧ ∀ r : Fin 3, r = i ∨ r = j ∨ r = l := by
  decide

variable {k Q : Type*} [Field k] [CharP k 2]

theorem expand (c : I → k) (h : ∀ a b, c (a+b) = c a + c b) (a : I) :
    c a = ∑ i, scalar k (a i) * c (bit i) := by
  have z : c 0 = 0 := by
    have e := h 0 0
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero (c 0)).trans e)).symm
  have p (i : Fin 3) : c (Pi.single i (a i)) = scalar k (a i) * c (bit i) := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (a i) with e|e <;> simp [e,z,bit]
  have e : (Pi.single 0 (a 0) : I) + ((Pi.single 1 (a 1) : I) + (Pi.single 2 (a 2) : I)) = a := by
    funext j; fin_cases j <;> simp
  calc
    c a = c ((Pi.single 0 (a 0) : I) + ((Pi.single 1 (a 1) : I) + (Pi.single 2 (a 2) : I))) := congrArg c e.symm
    _ = _ := by rw [h,h,p,p,p]; simp [Fin.sum_univ_succ]

theorem isolate (c : I → k) (h : ∀ a b, c (a+b) = c a + c b)
    {i j l : Fin 3} (ij : i ≠ j) (il : i ≠ l) (all : ∀ r : Fin 3, r = i ∨ r = j ∨ r = l)
    (u : c (bit i) ≠ 0) (v : c (bit i + bit l) ≠ 0) (z : c (bit j) = 0) (a : I) :
    (c (bit i) * c (bit i + bit l))⁻¹ * (c a * c a + c (bit l) * c a) = scalar k (a i) := by
  let d (x : I) := c x * c x + c (bit l) * c x
  have e (x y : I) : d (x+y) = d x + d y := by
    unfold d
    rw [h]
    linear_combination PencilElimination.twice (k := k) (c x * c y)
  have f : d (bit i) = c (bit i) * c (bit i + bit l) := by unfold d; rw [h]; ring
  change _ * d a = _
  rw [expand d e,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),f,mul_left_comm,
    inv_mul_cancel₀ (mul_ne_zero u v),mul_one]
  intro r _ ne
  rcases all r with w|w|w
  · exact (ne w).elim
  · rw [w]; simp [d,z]
  rw [w]; unfold d; rw [PencilElimination.twice (k := k),mul_zero]

variable [LieRing Q] [LieAlgebra k Q] (R : I → Submodule k Q)
  (top : (⨆ a, R a) = ⊤)
  (big : ∀ a, a ≠ 0 → ∃ x ∈ R a, x ≠ 0)
  (op : Fin 3 → LieDerivation k Q Q)
  (act : ∀ i a, ∀ x ∈ R a, op i x = scalar k (a i) • x)

include top in
theorem extend {P : Q → Prop} (m : ∀ a, ∀ x ∈ R a, P x) (z : P 0)
    (g : ∀ x y, P x → P y → P (x+y)) (x : Q) : P x := by
  have u : x ∈ ⨆ a, R a := by rw [top]; trivial
  exact Submodule.iSup_induction R (motive := P) u m z g

include big act in
theorem independent : LinearIndependent k op := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨x,m,n⟩ := big _ (nz i)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hc
  have e := DFunLike.congr_fun hc x
  simp only [LieDerivation.add_apply,LieDerivation.smul_apply,LieDerivation.zero_apply,act _ _ _ m] at e
  fin_cases i <;> simpa [bit,n] using e

def frame (inside : ∀ i, op i ∈ envelope k Q) (t : (⨆ a, R a) = ⊤)
    (b : ∀ a, a ≠ 0 → ∃ x ∈ R a, x ≠ 0)
    (f : ∀ i a, ∀ x ∈ R a, op i x = scalar k (a i) • x) : Frame k Q 3 where
  op := op
  inside := inside
  independent := independent R b op f
  commute i j x := by
    refine extend R t (P := fun y => op i (op j y) = op j (op i y)) ?_ ?_ ?_ x
    · intro a x m; rw [f _ _ _ m,f _ _ _ m,map_smul,map_smul,f _ _ _ m,f _ _ _ m,smul_comm]
    · simp
    intro x y g h; rw [map_add,map_add,map_add,map_add,g,h]
  idem i x := by
    refine extend R t (P := fun y => op i (op i y) = op i y) ?_ ?_ ?_ x
    · intro a x m
      rw [f _ _ _ m,map_smul,f _ _ _ m]
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (a i) with h|h <;> simp [h]
    · simp
    intro x y g h; rw [map_add,map_add,g,h]

end LieCharTwo.BinaryDiagonal
