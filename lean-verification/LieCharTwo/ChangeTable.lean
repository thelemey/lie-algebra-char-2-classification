import LieCharTwo.ChangeCheck
import LieCharTwo.PlaneLie
import LieCharTwo.QuadraticChange

namespace LieCharTwo.ChangeTable

open Module PlaneData PlaneBits ChangeCheck

variable (k : Type*) [Field k] [CharP k 2]

theorem compose (A B : I → ℕ) (i : I) :
    op k A (op k B (e k i)) = vec k (image A (B i)) := by
  rw [applyOp]
  exact act k (op k A) _ (applyOp k A) _

theorem out (A : I → ℕ) (i j : I) :
    op k A (bracket k (e k i) (e k j)) = vec k (image A (br i j)) := by
  rw [basis]
  exact act k (op k A) _ (applyOp k A) _

theorem first (A : I → ℕ) (i j : I) :
    bracket k (op k A (e k i)) (e k j) = vec k (right (A i) j) := by
  rw [applyOp]
  exact act k ((bracket k).flip (e k j)) _ (fun u => basis k u j) _

theorem second (A : I → ℕ) (i j : I) :
    bracket k (e k i) (op k A (e k j)) = vec k (left i (A j)) := by
  rw [applyOp]
  exact act k (bracket k (e k i)) _ (basis k i) _

theorem pair (A B : I → ℕ) (i j : I) :
    bracket k (op k A (e k i)) (op k B (e k j)) = vec k (PlaneData.mul (A i) (B j)) := by
  rw [applyOp,applyOp,product]

theorem laws (a : M) :
    letI := PlaneLie.ring k
    letI := PlaneLie.algebra k
    QuadraticChange.Laws (e k) (op k (D a)) (op k (R a)) := by
  letI := PlaneLie.ring k
  letI := PlaneLie.algebra k
  constructor
  · intro i; rw [compose,(squares a i).1,zero]
  · intro i; rw [compose,(squares a i).2.1,zero]
  · intro i; rw [compose,(squares a i).2.2.1,zero]
  · intro i; rw [compose,(squares a i).2.2.2,zero]
  · intro i j
    change op k (D a) (bracket k (e k i) (e k j)) =
      bracket k (op k (D a) (e k i)) (e k j) + bracket k (e k i) (op k (D a) (e k j))
    rw [out,first,second,← sum,(checked a i j).1]
  · intro i j
    change op k (R a) (bracket k (e k i) (e k j)) =
      bracket k (op k (R a) (e k i)) (e k j) + bracket k (e k i) (op k (R a) (e k j)) +
        bracket k (op k (D a) (e k i)) (op k (D a) (e k j))
    rw [out,first,second,pair,← sum,← sum,(checked a i j).2.1]
  · intro i j
    change bracket k (op k (R a) (e k i)) (op k (D a) (e k j)) +
      bracket k (op k (D a) (e k i)) (op k (R a) (e k j)) = 0
    rw [pair,pair,← sum,(checked a i j).2.2.1,zero]
  intro i j
  exact (pair k (R a) (R a) i j).trans ((congrArg (vec k) (checked a i j).2.2.2).trans (zero k))

theorem move (a : M) (c : k) :
    letI := PlaneLie.ring k
    letI := PlaneLie.algebra k
    ∃ U : (I → k) ≃ₗ⁅k⁆ (I → k), ∀ i : I, U (e k i) = e k i +
      c • vec k (mask (D a i)) + c^2 • vec k (mask (R a i)) := by
  letI := PlaneLie.ring k
  letI := PlaneLie.algebra k
  obtain ⟨U,h⟩ := QuadraticChange.auto _ _ _ (laws k a) c
  exact ⟨U,fun i => by rw [h,applyOp,applyOp]⟩

end LieCharTwo.ChangeTable
