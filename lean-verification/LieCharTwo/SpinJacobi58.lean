import LieCharTwo.SpinJacobi58A
import LieCharTwo.SpinJacobi58B
import LieCharTwo.SpinJacobi58C
import LieCharTwo.SpinJacobi58D
import LieCharTwo.SpinJacobi58E
import LieCharTwo.SpinJacobi58F

namespace LieCharTwo.SpinJacobi58

open SparseEight SpinData58

/- All 32509 strictly increasing triples. The other orders and repetitions
are treated by symmetry and alternation in the multilinear argument. -/
set_option maxHeartbeats 4000000 in
theorem sorted : ∀ i j l : I, i < j → j < l → cyclic data i j l = (0,0,0) := by
  intro i
  fin_cases i
  · exact SpinJacobi58A.row0
  · exact SpinJacobi58A.row1
  · exact SpinJacobi58A.row2
  · exact SpinJacobi58A.row3
  · exact SpinJacobi58A.row4
  · exact SpinJacobi58B.row5
  · exact SpinJacobi58B.row6
  · exact SpinJacobi58B.row7
  · exact SpinJacobi58B.row8
  · exact SpinJacobi58B.row9
  · exact SpinJacobi58B.row10
  · exact SpinJacobi58C.row11
  · exact SpinJacobi58C.row12
  · exact SpinJacobi58C.row13
  · exact SpinJacobi58C.row14
  · exact SpinJacobi58C.row15
  · exact SpinJacobi58C.row16
  · exact SpinJacobi58C.row17
  · exact SpinJacobi58D.row18
  · exact SpinJacobi58D.row19
  · exact SpinJacobi58D.row20
  · exact SpinJacobi58D.row21
  · exact SpinJacobi58D.row22
  · exact SpinJacobi58D.row23
  · exact SpinJacobi58D.row24
  · exact SpinJacobi58D.row25
  · exact SpinJacobi58D.row26
  · exact SpinJacobi58E.row27
  · exact SpinJacobi58E.row28
  · exact SpinJacobi58E.row29
  · exact SpinJacobi58E.row30
  · exact SpinJacobi58E.row31
  · exact SpinJacobi58E.row32
  · exact SpinJacobi58E.row33
  · exact SpinJacobi58E.row34
  · exact SpinJacobi58E.row35
  · exact SpinJacobi58E.row36
  · exact SpinJacobi58E.row37
  · exact SpinJacobi58E.row38
  · exact SpinJacobi58F.row39
  · exact SpinJacobi58F.row40
  · exact SpinJacobi58F.row41
  · exact SpinJacobi58F.row42
  · exact SpinJacobi58F.row43
  · exact SpinJacobi58F.row44
  · exact SpinJacobi58F.row45
  · exact SpinJacobi58F.row46
  · exact SpinJacobi58F.row47
  · exact SpinJacobi58F.row48
  · exact SpinJacobi58F.row49
  · exact SpinJacobi58F.row50
  · exact SpinJacobi58F.row51
  · exact SpinJacobi58F.row52
  · exact SpinJacobi58F.row53
  · exact SpinJacobi58F.row54
  · exact SpinJacobi58F.row55
  · exact SpinJacobi58F.row56
  · exact SpinJacobi58F.row57
  · exact SpinJacobi58F.row58

end LieCharTwo.SpinJacobi58
