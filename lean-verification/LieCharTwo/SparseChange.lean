import LieCharTwo.SparsePairs

namespace LieCharTwo.SparseChange

open PackedEight SparseEight SparsePairs Module
open PairMinor (F val)

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

omit [CharP k 2] in
theorem separate {n : ℕ} {M N : Matrix (Fin n) (Fin n) k} (h : M * N = 1) (c : Fin n → k)
    (g : ∀ j, ∑ i, c i * M i j = 0) : c = 0 := by
  have t : Matrix.vecMul c M = 0 := funext g
  have u := congrArg (fun v => Matrix.vecMul v N) t
  simpa only [Matrix.vecMul_vecMul,h,Matrix.vecMul_one,Matrix.zero_vecMul] using u

variable (t : J → Chunk) (v : A → F → Chunk) (back : I → Row)
  (inv : ∀ i, product (rows t v i) back 59 = axis i)

include hz inv in
theorem independent : LinearIndependent k (fun i => vec z (rows t v i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have g : c = 0 := by
    apply separate (PackedEight.inverse z hz _ _ inv)
    intro j
    have e := congrFun hc j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mat,Matrix.of_apply,vec] using e
  exact congrFun g i

include hz inv in
theorem basis : ∃ b : Basis Idx k (I → k), ∀ i, b i = vec z (out (assemble t v i)) := by
  have l := (independent z hz t v back inv).comp order order.injective
  have e := l.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_congr order,Module.finrank_pi])
  refine ⟨Basis.mk l (ge_of_eq e),fun i => ?_⟩
  rw [Basis.mk_apply]
  change vec z (out (assemble t v (decode (encode i)))) = _
  rw [left]

end LieCharTwo.SparseChange
