import LieCharTwo.Models
import LieCharTwo.Weights

namespace LieCharTwo

universe u
open Module

/-- The transition hypothesis is stronger than full support. The same x works for all b. -/
def Frame.Transitions {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
    {n : ℕ} (T : Frame k L n) : Prop :=
  ∀ a : Index n, a ≠ 0 → ∃ x ∈ T.X a, ∀ b : Index n, b ≠ 0 → b ≠ a →
    Set.BijOn (fun y : L => ⁅x, y⁆) (↑(T.X b) : Set L) (↑(T.X (a + b)) : Set L)

variable {k : Type u} [Field k] [CharP k 2]

def Model.LinearBranch (n d : ℕ) (A : Model k) : Prop :=
  A.rank n ∧ ∃ T : Frame k A.V n, T.Full d ∧ T.H ≠ ⊥ ∧ T.Transitions

theorem Model.linear_dimension {A : Model k} {n d : ℕ} (h : A.LinearBranch n d) :
    (2^n - 1)*d < A.dim := by
  obtain ⟨_, T, hf, hz, _⟩ := h
  have hp : finrank k T.H ≠ 0 := fun e => hz (Submodule.finrank_eq_zero.mp e)
  unfold Model.dim
  rw [T.dim_full hf]
  omega

/-- One finite system of polynomial tests and rational structure constants.
A common denominator is required to be nonzero at every accepted point. -/
structure Chart (k : Type u) [Field k] (m : ℕ) where
  size : ℕ
  equations : Finset (MvPolynomial (Fin m) k)
  denom : MvPolynomial (Fin m) k
  coeff : Fin size → Fin size → Fin size → MvPolynomial (Fin m) k

variable {m : ℕ}

def Chart.accepts (C : Chart k m) (p : Fin m → k) : Prop :=
  MvPolynomial.eval p C.denom ≠ 0 ∧ ∀ f ∈ C.equations, MvPolynomial.eval p f = 0

def Chart.presents (C : Chart k m) (p : Fin m → k) (A : Model k) : Prop :=
  ∃ e : Basis (Fin C.size) k A.V, ∀ i j t,
    e.repr ⁅e i, e j⁆ t = MvPolynomial.eval p (C.coeff i j t) / MvPolynomial.eval p C.denom

/-- Every accepted entry gives a genuine model. Every model in the branch occurs,
up to ordinary change of basis. Repetitions and unused coordinates are allowed. -/
def ChartCover (P : Model k → Prop) (m : ℕ) : Prop :=
  ∃ count : ℕ, ∃ charts : Fin count → Chart k m,
    (∀ i p, (charts i).accepts p → ∃ A, P A ∧ (charts i).presents p A) ∧
    ∀ A, P A ↔ ∃ i p, (charts i).accepts p ∧ (charts i).presents p A

def matrixBudget (n d : ℕ) := ((n+d-3)*2^(n-1)+1)*d^2 + (n+d-2)*d - 1

def bracketBudget (n d : ℕ) := (2^n-1-n)*(d^3-d^2) + n*(n-1)*d^3

omit [CharP k 2] in
theorem choose_budget (P : Model k → Prop) (a b : ℕ) (ha : ChartCover P a)
    (hb : ChartCover P b) : ChartCover P (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

end LieCharTwo
