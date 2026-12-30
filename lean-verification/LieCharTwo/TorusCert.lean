import LieCharTwo.TorusChart

namespace LieCharTwo.TorusCert

open Module PackedEight SparseEight SparsePairs TorusChart
open PairMinor (F val)

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

set_option maxHeartbeats 1000000 in
theorem check (z : k) (hz : z^3 = z+1) (T : Data) (t : J → Chunk) (v : A → F → Chunk)
    (inner : A → F → J → Row) (dual : A → A → F → Row)
    (b : Basis Idx k L) (embed : (I → k) →ₗ[k] L)
    (rule : ∀ x y, ⁅embed x,embed y⁆ = embed (SparseEight.bracket z T x y))
    (e : ∀ i, b i = embed (vec z (out (assemble t v i))))
    (hc : ∀ i j, pair T (t i) (t j) = (0,0,0))
    (he : ∀ a i j, pair T (t j) (v a i) = pick (bit a j) (out (v a i)))
    (hb : ∀ a i j, pair T (v a i) (v a j) = combine (inner a i) j (fun r => out (t r)))
    (hr : ∀ a d, a ≠ d → ∀ i : F, product (gram (inner a i) d) (dual a d) 8 = (2^i.val,0,0))
    : (∀ i j, ⁅tor b i,tor b j⁆ = 0) ∧
      (∀ a i j, ⁅tor b j,root b a i⁆ = if bit a j then root b a i else 0) ∧ Tests b := by
  have act : ∀ a i j, ⁅tor b j,root b a i⁆ = if bit a j then root b a i else 0 := by
    intro a i j
    simp only [tor,root,e,assemble,rule,SparsePairs.bracket z hz,he,select]
    split <;> simp
  refine ⟨?_,act,?_⟩
  · intro i j
    simp only [tor,e,assemble,rule,SparsePairs.bracket z hz,hc,SparseEight.zero,map_zero]
  · intro a d ne
    refine ⟨mat z (fun i => gram (inner a i) d),mat z (dual a d),PackedEight.inverse z hz _ _ (hr a d ne),?_⟩
    intro i j x hx
    have br : ⁅root b a i,root b a j⁆ = ∑ r : J, val z (PackedEight.get (inner a i r) j.val) • tor b r := by
      simp only [root,tor,e,assemble,rule,SparsePairs.bracket z hz,hb,combination z hz,map_sum,map_smul]
    rw [br,sum_lie]
    change _ = val z (PackedEight.get (gram (inner a i) d) j.val) • x
    rw [pairing,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro u _
    rw [smul_lie,action b act d u hx]
    split <;> simp

set_option maxHeartbeats 1000000 in
theorem chart (z : k) (hz : z^3 = z+1) (T : Data) (t : J → Chunk) (v : A → F → Chunk)
    (inner : A → F → J → Row) (dual : A → A → F → Row)
    (b : Basis Idx k L) (embed : (I → k) →ₗ[k] L)
    (rule : ∀ x y, ⁅embed x,embed y⁆ = embed (SparseEight.bracket z T x y))
    (e : ∀ i, b i = embed (vec z (out (assemble t v i))))
    (hc : ∀ i j, pair T (t i) (t j) = (0,0,0))
    (he : ∀ a i j, pair T (t j) (v a i) = pick (bit a j) (out (v a i)))
    (hb : ∀ a i j, pair T (v a i) (v a j) = combine (inner a i) j (fun r => out (t r)))
    (hr : ∀ a d, a ≠ d → ∀ i : F, product (gram (inner a i) d) (dual a d) 8 = (2^i.val,0,0))
    (hg : pair T (v 5 1) (v 5 5) = out (t 0) ∧ pair T (v 0 0) (v 0 2) = out (t 1) ∧
      pair T (v 1 0) (v 1 2) = add (out (t 2)) (out (t 0))) : Chart b := by
  obtain ⟨co,ac,ok⟩ := check z hz T t v inner dual b embed rule e hc he hb hr
  refine ⟨co,ac,ok,?_⟩
  simp only [tor,root,e,assemble,rule,SparsePairs.bracket z hz,hg.1,hg.2.1,hg.2.2,SparseEight.sum,map_add,and_self]

end LieCharTwo.TorusCert
