import LieCharTwo.SpinCut58
import LieCharTwo.ExtensionDerived
import LieCharTwo.TorusCert

namespace LieCharTwo.SpinChart58

open Module PackedEight SparseEight SparsePairs SpinTorus58 ExtensionDerived

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

set_option maxHeartbeats 1500000 in
theorem chart :
    letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    ∃ b : Basis Idx k (I → k), TorusFrame.Action b ∧ TorusChart.Tests b ∧ Generators b ∧
      TorusChart.tor b 2 = (Pi.basisFun k I) 58 := by
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  obtain ⟨b,e⟩ := SparseChange.basis z hz tor roots back SpinTorus58.inverse
  obtain ⟨co,ac,t⟩ := TorusCert.check z hz SpinData58.data tor roots SpinTorus58.inner SpinTorus58.dual
    b LinearMap.id (SpinLie58.bracket z hz) e commute eigen SpinTorus58.brackets SpinTorus58.ranks
  refine ⟨b,⟨co,ac⟩,t,⟨⟨PairMinor.val z (PackedEight.get (factor 4) 0),?_⟩,
    ⟨PairMinor.val z (PackedEight.get (factor 6) 0),?_⟩⟩,?_⟩
  · simp only [TorusChart.root,TorusChart.tor,e,assemble,SpinLie58.bracket z hz,SparsePairs.bracket z hz,
      SpinCut58.first,SparseEight.sum,SparseEight.mul z hz]
  · simp only [TorusChart.root,TorusChart.tor,e,assemble,SpinLie58.bracket z hz,SparsePairs.bracket z hz,
      SpinCut58.second,SparseEight.sum,SparseEight.mul z hz]
  simp only [TorusChart.tor,e,assemble,SpinCut58.outer,SparseEight.unit,Pi.basisFun_apply]

theorem witness :
    letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    ∃ b : Basis Idx k (I → k), TorusFrame.Action b ∧ TorusChart.Tests b ∧ Generators b ∧
      ExtensionSquare.Witness (SpinCut58.ideal z hz) (TorusChart.tor b 2) := by
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  obtain ⟨b,h,t,g,d⟩ := chart z hz
  refine ⟨b,h,t,g,?_,ExtensionDerived.split _ b h g (SpinCut58.closed z hz),
    ⟨(Pi.basisFun k I) 2,?_,?_⟩,SpinCut58.model z hz,TorusFrame.faithful b h⟩
  · rw [d]
    change (Pi.basisFun k I) 58 58 ≠ 0
    simp
  · change (Pi.basisFun k I) 2 58 = 0
    simp
  intro x
  rw [d,SpinLie58.squares z hz 2,SpinCut58.sq,SparseEight.unit,Pi.basisFun_apply]

end LieCharTwo.SpinChart58
