import LieCharTwo.MatrixSystem
import LieCharTwo.MatrixScalars

namespace LieCharTwo.MatrixRatio

open Module MatrixSystem Transvections

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  {F G D H K : End k E} {n m l x y w : k}
  (τ : End k E →ₗ[k] k) (s : τ 1 = 0) (d : τ D = 1)

include s d in
theorem initial {z : k} (h : Row F H D ((0 : k) • 1) (x • 1) ((0 : k) • 1) n l l 1)
    (g : Row F (z • 1) D ((0 : k) • 1) (y • 1) 0 l l l 1) : τ H = x+y := by
  have a := difference h τ s d
  rw [← zero_smul k (1 : End k E)] at g
  have b := difference g τ s d
  rw [map_smul,s,smul_zero] at b
  linear_combination a - b - twice (k := k) x

omit [CharP k 2] in
theorem measure (φ : End k E →ₗ[k] k) (i : φ 1 = 1) (hl : l ≠ 0)
    (h : Row F H D ((0 : k) • 1) (x • 1) ((0 : k) • 1) n l l 1)
    (e : Row G K D (x • 1) ((0 : k) • 1) (w • 1) n l 0 1) :
    φ K - φ H + (φ G - φ F) + (n/l*x + (n+l)/l*w) = x := by
  have a := congrArg φ (reduce h)
  have b := congrArg φ (reduce e)
  simp only [map_add,map_smul,smul_eq_mul,i,map_zero,mul_zero,zero_add,add_zero,mul_one,div_self hl,one_mul] at a b
  linear_combination b - a

theorem ratio {a : k} (hn : n ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) (r : l = n + m)
    (u : l/m*(x+y) + a + (n/l*x + m/l*w) = x)
    (v : l/n*(w+y) + a + (m/l*w + n/l*x) = w) : n^2 * (x+y) = m^2 * (w+y) := by
  apply MatrixScalars.ratio hn hm hl r
  apply mul_left_cancel₀ hl
  rw [mul_add,mul_div_cancel₀ _ hl,← mul_div_assoc,← mul_div_assoc]
  linear_combination u + v - twice (k := k) (a + (n/l*x + m/l*w))

include s d in
theorem axis {z : k} (φ : End k E →ₗ[k] k) (i : φ 1 = 1) (hl : l ≠ 0) (r : m = n+l)
    (h : Row F H D ((0 : k) • 1) (x • 1) ((0 : k) • 1) n l l 1)
    (g : Row F (z • 1) D ((0 : k) • 1) (y • 1) 0 l l l 1)
    (e : Row G K D (x • 1) ((0 : k) • 1) (w • 1) n l 0 1)
    (p : K = H + (l/m * τ H) • (1 : End k E)) :
    l/m*(x+y) + (φ G - φ F) + (n/l*x + m/l*w) = x := by
  have t := measure φ i hl h e
  rwa [p,map_add,map_smul,i,smul_eq_mul,mul_one,add_sub_cancel_left,initial τ s d h g,← r] at t

end LieCharTwo.MatrixRatio
