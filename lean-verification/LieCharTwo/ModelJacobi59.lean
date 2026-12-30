import LieCharTwo.ModelData59

namespace LieCharTwo.ModelJacobi59

open SparseEight ModelData59

/- All 32509 strictly increasing triples. The other orders and repetitions
are treated by symmetry and alternation in the multilinear argument. -/
set_option maxHeartbeats 160000000 in
theorem sorted : ∀ i j l : I, i < j → j < l → cyclic data i j l = (0,0,0) := by
  decide +kernel

end LieCharTwo.ModelJacobi59
