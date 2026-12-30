import LieCharTwo.PlaneData

namespace LieCharTwo.ChangeCheck

open PlaneData

def image (A : I → ℕ) (u : ℕ) := run u fun l => mask (A l)
def left (i : I) (u : ℕ) := run u fun l => mask (br i l)
def right (u : ℕ) (j : I) := run u fun l => mask (br l j)

def test (a : M) (i j : I) :=
  image (D a) (br i j) = right (D a i) j ^^^ left i (D a j) ∧
  image (R a) (br i j) = (right (R a i) j ^^^ left i (R a j)) ^^^ mul (D a i) (D a j) ∧
  mul (R a i) (D a j) ^^^ mul (D a i) (R a j) = 0 ∧ mul (R a i) (R a j) = 0

def nil (a : M) (i : I) :=
  image (D a) (D a i) = 0 ∧ image (D a) (R a i) = 0 ∧
  image (R a) (D a i) = 0 ∧ image (R a) (R a i) = 0

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem squares : ∀ a i, nil a i := by unfold nil; decide +kernel

theorem row0 : ∀ i j, test 0 i j := by unfold test; decide +kernel
theorem row1 : ∀ i j, test 1 i j := by unfold test; decide +kernel
theorem row2 : ∀ i j, test 2 i j := by unfold test; decide +kernel
theorem row3 : ∀ i j, test 3 i j := by unfold test; decide +kernel
theorem row4 : ∀ i j, test 4 i j := by unfold test; decide +kernel
theorem row5 : ∀ i j, test 5 i j := by unfold test; decide +kernel
theorem row6 : ∀ i j, test 6 i j := by unfold test; decide +kernel
theorem row7 : ∀ i j, test 7 i j := by unfold test; decide +kernel
theorem row8 : ∀ i j, test 8 i j := by unfold test; decide +kernel
theorem row9 : ∀ i j, test 9 i j := by unfold test; decide +kernel
theorem row10 : ∀ i j, test 10 i j := by unfold test; decide +kernel
theorem row11 : ∀ i j, test 11 i j := by unfold test; decide +kernel
theorem row12 : ∀ i j, test 12 i j := by unfold test; decide +kernel
theorem row13 : ∀ i j, test 13 i j := by unfold test; decide +kernel
theorem row14 : ∀ i j, test 14 i j := by unfold test; decide +kernel
theorem row15 : ∀ i j, test 15 i j := by unfold test; decide +kernel

theorem checked (a : M) : ∀ i j, test a i j := by
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15

end LieCharTwo.ChangeCheck
