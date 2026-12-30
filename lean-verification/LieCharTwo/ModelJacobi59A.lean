import LieCharTwo.ModelData59

namespace LieCharTwo.ModelJacobi59A

open SparseEight ModelData59

set_option maxHeartbeats 20000000 in
theorem row0 : ∀ l m : I, (0 : I) < l → l < m → cyclic data 0 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1 : ∀ l m : I, (1 : I) < l → l < m → cyclic data 1 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2 : ∀ l m : I, (2 : I) < l → l < m → cyclic data 2 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3 : ∀ l m : I, (3 : I) < l → l < m → cyclic data 3 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4 : ∀ l m : I, (4 : I) < l → l < m → cyclic data 4 l m = (0,0,0) := by
  decide +kernel

end LieCharTwo.ModelJacobi59A
