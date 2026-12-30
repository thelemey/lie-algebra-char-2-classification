import LieCharTwo.SpecialPoint

namespace LieCharTwo.RechartParam

open FanoDirections PencilElimination

variable {k : Type*} [Field k] [CharP k 2]

def asq (x : k) := x^2+x

theorem expand (x y : k) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_mul,add_zero]

theorem sum (x y : k) : asq (x+y) = asq x+asq y := by
  unfold asq
  rw [expand]
  ring

theorem nz {x : k} (h : x ≠ 0) (e : x ≠ 1) : asq x ≠ 0 := by
  have t : x+1 ≠ 0 := fun g => e ((neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact g : (1 : k) + x = 0)).symm.trans (PencilTable.minus 1))
  rw [show asq x = x*(x+1) by unfold asq; ring]
  exact mul_ne_zero h t

def eta (b x : k) := asq x / asq b
def shift (b r x : k) := eta b r * x + r * eta b x

theorem additive (b r x y : k) : shift b r (x+y) = shift b r x + shift b r y := by
  simp only [shift,eta,sum]
  ring

theorem zero (b r : k) : shift b r 0 = 0 := by simp [shift,eta,asq]

theorem one (b r : k) : shift b r 1 = eta b r := by
  rw [shift,eta,eta,show asq (1 : k) = 0 by rw [asq,one_pow,twice (k := k)],zero_div,mul_zero,
    add_zero,mul_one]

theorem read {b : k} (h : asq b ≠ 0) (r : k) : shift b r b + shift b r 1 * b = r := by
  rw [one,shift,show eta b b = 1 from div_self h,mul_one,add_right_comm,twice (k := k),zero_add]

theorem equation (b : k) (r x : k) (t : eta b x ^ 2 = eta b x) :
    asq (shift b r x) = asq (eta b r) * x^2 := by
  rw [shift,asq,expand,mul_pow,mul_pow,t,asq]
  have e : asq r * eta b x = eta b r * asq x := by unfold eta; ring
  unfold asq at e
  linear_combination e + eta b r * twice (k := k) x

theorem cancels (r x y b : k) :
    shift b r y * x + shift b r x * y = r * (eta b y * x + eta b x * y) := by
  unfold shift
  linear_combination eta b r * x * twice (k := k) y

theorem shift_ne {b : k} (h : asq b ≠ 0) {r : k} (n : asq r ≠ 0)
    (d : asq r ≠ asq b) (x : k) (t : eta b x ^ 2 = eta b x) : 1 + shift b r x ≠ 0 := by
  intro z
  have o : shift b r x = 1 := (neg_eq_of_add_eq_zero_right z).symm.trans (PencilTable.minus 1)
  have e := equation b r x t
  rw [o,show asq (1 : k) = 0 by rw [asq,one_pow,twice (k := k)]] at e
  by_cases a : x = 0
  · rw [a,zero] at o; exact zero_ne_one o
  have v := (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ a)
  have g : eta b r = 1 := by
    by_contra f
    exact nz (div_ne_zero n h) f v
  exact d ((div_eq_one_iff_eq h).mp g)

end LieCharTwo.RechartParam
