import LieCharTwo.PencilObstruction

namespace LieCharTwo.PencilCoefficients

open PencilObstruction

variable {k : Type*} [Field k] [CharP k 2] {a b c x y : k}

/-- The input, middle and output changes for the path through i+j in Note 207. -/
def path (a b c : k) :=
  1 / (a * (a+b)) + 1 / (a * (b+c)) + 1 / ((b+c) * (a+b))

theorem sum (na : a ≠ 0) (ab : a+b ≠ 0) (bc : b+c ≠ 0) :
    path a b c = alpha a b c := by
  have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  unfold path alpha
  field_simp
  linear_combination (a+b)*ch

/-- Interchanging j and k interchanges a and b. The middle denominator changes too. -/
theorem swapped (nb : b ≠ 0) (ab : a+b ≠ 0) (ac : a+c ≠ 0) :
    path b a c = c / (b * (a+c) * (a+b)) := by
  rw [sum nb (by rwa [add_comm]) ac,alpha,add_comm b a]

/-- The second coefficient printed in (3) cannot equal the swapped sum. -/
theorem mismatch (nb : b ≠ 0) (nc : c ≠ 0) (ab : a+b ≠ 0) (ac : a+c ≠ 0) (bc : b+c ≠ 0) :
    path b a c ≠ eta a b c := by
  rw [swapped nb ab ac,eta]
  intro e
  field_simp at e
  have h : b = a := by linear_combination e
  exact ab (by rw [h,CharTwo.add_self_eq_zero])

/-- Scalar comparison at i and i+j, using the two actual path sums. -/
def Compare (a b c x y : k) : Prop :=
  path a (b+c) c * path a b c * x = path (b+c) a c * path b a c * y

theorem comparison (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ab : a+b ≠ 0) (ac : a+c ≠ 0) (bc : b+c ≠ 0) (abc : a+(b+c) ≠ 0) :
    Compare a b c x y ↔ a^2*y = (a+c)^2*x := by
  have t : b+c+c = b := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [Compare,sum na abc (by rwa [t]),sum na ab bc,swapped bc abc ac,swapped nb ab ac,
    alpha,alpha,t]
  field_simp
  constructor <;> intro e <;> linear_combination -e

/-- For *every* nonzero first square, both comparisons have nonzero solutions
satisfying precisely the additivity used at the end of §5. This only models scalars. -/
theorem compatible (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ab : a+b ≠ 0) (ac : a+c ≠ 0) (bc : b+c ≠ 0) (abc : a+(b+c) ≠ 0) (nx : x ≠ 0) :
    ∃ y z : k, y ≠ 0 ∧ z ≠ 0 ∧ y+z = x ∧ Compare a b c x y ∧ Compare a b (c+a) x z := by
  have t : a+(c+a) = c := by rw [← add_assoc,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  have t' : b+(c+a) = a+(b+c) := by rw [← add_assoc,add_comm]
  have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  refine ⟨(a+c)^2*x/a^2,c^2*x/a^2,by positivity,by positivity,?_,?_,?_⟩
  · field_simp
    linear_combination c*(a+c)*ch
  · rw [comparison na nb nc ab ac bc abc]
    field_simp
  · rw [comparison na nb (by rwa [add_comm]) ab (by rwa [t]) (by rwa [t'])
      (by rwa [← add_assoc b,add_comm a,add_assoc,CharTwo.add_self_eq_zero,add_zero]),t]
    field_simp

end LieCharTwo.PencilCoefficients
