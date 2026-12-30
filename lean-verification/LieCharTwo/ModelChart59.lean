import LieCharTwo.TorusCert
import LieCharTwo.ModelLie59
import LieCharTwo.ModelTorus59

namespace LieCharTwo.ModelChart59

open Module SparseEight SparsePairs ModelTorus59

theorem chart {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1) :
    letI := ModelLie59.ring z hz
    letI := ModelLie59.algebra z hz
    ∃ b : Basis Idx k (I → k), TorusChart.Chart b ∧
      ∀ i, b i = vec z (out (assemble tor roots i)) := by
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  obtain ⟨b,e⟩ := SparseChange.basis z hz tor roots back ModelTorus59.inverse
  exact ⟨b,TorusCert.chart z hz ModelData59.data tor roots ModelTorus59.inner ModelTorus59.dual b LinearMap.id
    (ModelLie59.bracket z hz) e commute eigen brackets ranks generators,e⟩

end LieCharTwo.ModelChart59
