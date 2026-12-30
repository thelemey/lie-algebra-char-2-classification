import LieCharTwo.SpinLie58
import LieCharTwo.SpinTorus58
import LieCharTwo.CubicTorus

namespace LieCharTwo.SpinCut58

open PackedEight SparseEight SparsePairs SpinData58 SpinTorus58

set_option maxHeartbeats 30000000 in
theorem cut : ∀ i j, PackedEight.get (cols data i j) 58 = 0 := by decide +kernel

theorem outer : out (tor 2) = axis 58 := by decide +kernel

theorem sq : pack (squares 2) = axis 58 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem first : pair data (roots 1 0) (roots 1 1) =
    add (out (tor 0)) (scale (factor 4) 0 (out (tor 2))) := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem second : pair data (roots 0 0) (roots 0 1) =
    add (out (tor 1)) (scale (factor 6) 0 (out (tor 2))) := by decide +kernel

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

theorem closed :
    letI := SpinLie58.ring z hz
    ∀ x y : I → k, ⁅x,y⁆ 58 = 0 := by
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  intro x y
  refine BasisJacobi.extend (Pi.basisFun k I) (P := fun u => ⁅u,y⁆ 58 = 0) ?_ (by simp) ?_ ?_ x
  · intro i
    refine BasisJacobi.extend (Pi.basisFun k I) (P := fun v => ⁅(Pi.basisFun k I) i,v⁆ 58 = 0)
      ?_ (by simp) ?_ ?_ y
    · intro j
      rw [SpinLie58.basis z hz]
      change PairMinor.val z (PackedEight.get (cols data i j) 58) = 0
      rw [cut] <;> rfl
    · intro a b ha hb; rw [lie_add,Pi.add_apply,ha,hb,add_zero]
    intro c a ha; rw [lie_smul,Pi.smul_apply,ha,smul_zero]
  · intro a b ha hb; rw [add_lie,Pi.add_apply,ha,hb,add_zero]
  intro c a ha; rw [smul_lie,Pi.smul_apply,ha,smul_zero]

noncomputable def ideal :
    letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    LieIdeal k (I → k) :=
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  { toSubmodule := LinearMap.ker (LinearMap.proj 58 : (I → k) →ₗ[k] k)
    lie_mem := fun {x y} _ => closed z hz x y }

theorem model :
    letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    (envelope k (I → k)).toSubmodule = LinearMap.range (ad k (I → k)) := by
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  apply CubicTorus.restricted (Pi.basisFun k I) (Pi.basisFun k I).span_eq
  intro i
  refine ⟨vec z (pack (squares i)),?_⟩
  apply DFunLike.ext
  intro x
  rw [ad_apply,square_apply,ad_apply,ad_apply]
  exact (SpinLie58.squares z hz i x).symm

end LieCharTwo.SpinCut58
