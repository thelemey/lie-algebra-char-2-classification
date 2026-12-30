import LieCharTwo.ModelData59

namespace LieCharTwo.ModelJacobi59B

open SparseEight ModelData59

set_option maxHeartbeats 20000000 in
theorem row5 : ∀ l m : I, (5 : I) < l → l < m → cyclic data 5 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row6 : ∀ l m : I, (6 : I) < l → l < m → cyclic data 6 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row7 : ∀ l m : I, (7 : I) < l → l < m → cyclic data 7 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row8 : ∀ l m : I, (8 : I) < l → l < m → cyclic data 8 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row9 : ∀ l m : I, (9 : I) < l → l < m → cyclic data 9 l m = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row10 : ∀ l m : I, (10 : I) < l → l < m → cyclic data 10 l m = (0,0,0) := by
  decide +kernel

end LieCharTwo.ModelJacobi59B
