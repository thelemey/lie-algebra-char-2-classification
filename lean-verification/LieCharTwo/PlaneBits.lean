import LieCharTwo.PlaneData

namespace LieCharTwo.PlaneBits

open Module LinearMap PlaneData

variable (k : Type*) [Field k] [CharP k 2]

def vec (x : ℕ) : I → k := fun i => if x.testBit i.val then 1 else 0
noncomputable def e := Pi.basisFun k I

omit [CharP k 2] in
theorem zero : vec k 0 = 0 := by funext i; simp [vec]

omit [CharP k 2] in
theorem unit (i : I) : vec k (2^i.val) = e k i := by
  funext j
  simp only [vec,e,Pi.basisFun_apply,Nat.testBit_two_pow,Fin.val_inj]
  by_cases f : j = i
  · subst j; simp
  simp [f,Ne.symm f]

theorem sum (a b : ℕ) : vec k (a ^^^ b) = vec k a + vec k b := by
  funext i
  simp only [vec,Nat.testBit_xor,Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;>
    simp [show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,one_add_one_eq_two]

theorem double : vec k 3 = e k 0 + e k 1 := by
  rw [← unit,← unit,← sum]
  rfl

theorem single (i : I) : vec k (mask i.val) = e k i := by
  have n : i.val ≠ 26 := by omega
  have m : i.val ≠ 27 := by omega
  rw [mask,if_neg n,if_neg m,Nat.mod_eq_of_lt i.isLt,unit]

theorem act (f : Module.End k (I → k)) (v : I → ℕ) (h : ∀ i, f (e k i) = vec k (v i))
    (a : ℕ) : f (vec k (mask a)) = vec k (run a v) := by
  unfold mask run
  split
  · rw [zero,map_zero]
  split
  · rw [double,map_add,h,h,sum]
  exact (congrArg f (unit k (Fin.ofNat 26 a))).trans (h _)

noncomputable def bracket : (I → k) →ₗ[k] (I → k) →ₗ[k] (I → k) :=
  (e k).constr k fun i => (e k).constr k fun j => vec k (mask (br i j))

noncomputable def op (u : I → ℕ) : Module.End k (I → k) :=
  (e k).constr k fun i => vec k (mask (u i))

theorem basis (i j : I) : bracket k (e k i) (e k j) = vec k (mask (br i j)) := by
  rw [bracket,Module.Basis.constr_basis,Module.Basis.constr_basis]

theorem applyOp (u : I → ℕ) (i : I) : op k u (e k i) = vec k (mask (u i)) := by
  rw [op,Module.Basis.constr_basis]

theorem product (a b : ℕ) :
    bracket k (vec k (mask a)) (vec k (mask b)) = vec k (PlaneData.mul a b) := by
  exact act k ((bracket k).flip (vec k (mask b)))
    (fun i => run b (fun j => mask (br i j)))
    (fun i => act k (bracket k (e k i)) (fun j => mask (br i j)) (basis k i) b) a

theorem triple (i j l : I) :
    bracket k (e k i) (bracket k (e k j) (e k l)) = vec k (nested i j l) := by
  rw [basis]
  exact act k (bracket k (e k i)) _ (basis k i) _

end LieCharTwo.PlaneBits
