import LieCharTwo.ModelJacobi59A
import LieCharTwo.ModelJacobi59B
import LieCharTwo.ModelJacobi59C
import LieCharTwo.ModelJacobi59D
import LieCharTwo.ModelJacobi59E
import LieCharTwo.ModelJacobi59F

namespace LieCharTwo.ModelJacobi59

open SparseEight ModelData59

/- All 32509 strictly increasing triples. The other orders and repetitions
are treated by symmetry and alternation in the multilinear argument. -/
set_option maxHeartbeats 4000000 in
theorem sorted : ∀ i j l : I, i < j → j < l → cyclic data i j l = (0,0,0) := by
  intro i
  fin_cases i
  · exact ModelJacobi59A.row0
  · exact ModelJacobi59A.row1
  · exact ModelJacobi59A.row2
  · exact ModelJacobi59A.row3
  · exact ModelJacobi59A.row4
  · exact ModelJacobi59B.row5
  · exact ModelJacobi59B.row6
  · exact ModelJacobi59B.row7
  · exact ModelJacobi59B.row8
  · exact ModelJacobi59B.row9
  · exact ModelJacobi59B.row10
  · exact ModelJacobi59C.row11
  · exact ModelJacobi59C.row12
  · exact ModelJacobi59C.row13
  · exact ModelJacobi59C.row14
  · exact ModelJacobi59C.row15
  · exact ModelJacobi59C.row16
  · exact ModelJacobi59C.row17
  · exact ModelJacobi59D.row18
  · exact ModelJacobi59D.row19
  · exact ModelJacobi59D.row20
  · exact ModelJacobi59D.row21
  · exact ModelJacobi59D.row22
  · exact ModelJacobi59D.row23
  · exact ModelJacobi59D.row24
  · exact ModelJacobi59D.row25
  · exact ModelJacobi59D.row26
  · exact ModelJacobi59E.row27
  · exact ModelJacobi59E.row28
  · exact ModelJacobi59E.row29
  · exact ModelJacobi59E.row30
  · exact ModelJacobi59E.row31
  · exact ModelJacobi59E.row32
  · exact ModelJacobi59E.row33
  · exact ModelJacobi59E.row34
  · exact ModelJacobi59E.row35
  · exact ModelJacobi59E.row36
  · exact ModelJacobi59E.row37
  · exact ModelJacobi59E.row38
  · exact ModelJacobi59F.row39
  · exact ModelJacobi59F.row40
  · exact ModelJacobi59F.row41
  · exact ModelJacobi59F.row42
  · exact ModelJacobi59F.row43
  · exact ModelJacobi59F.row44
  · exact ModelJacobi59F.row45
  · exact ModelJacobi59F.row46
  · exact ModelJacobi59F.row47
  · exact ModelJacobi59F.row48
  · exact ModelJacobi59F.row49
  · exact ModelJacobi59F.row50
  · exact ModelJacobi59F.row51
  · exact ModelJacobi59F.row52
  · exact ModelJacobi59F.row53
  · exact ModelJacobi59F.row54
  · exact ModelJacobi59F.row55
  · exact ModelJacobi59F.row56
  · exact ModelJacobi59F.row57
  · exact ModelJacobi59F.row58

end LieCharTwo.ModelJacobi59
