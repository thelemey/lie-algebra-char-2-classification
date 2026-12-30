import LieCharTwo.Transvections

namespace LieCharTwo.MatrixScalars

open Transvections

variable {k : Type*} [Field k] [CharP k 2]

theorem ratio {n m l x y w : k} (hn : n ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) (e : l = n + m)
    (r : (x+y)/m + (w+y)/n = (x+w)/l) : n^2 * (x+y) = m^2 * (w+y) := by
  field_simp at r
  subst l
  linear_combination r - m^2 * twice (k := k) (w+y) - n*m * twice (k := k) y

variable {z r A B C D : k} (hz : z ≠ 0) (hr : r ≠ 0) (e : r = 1+z)
  (s : z^2*A = r^2*C) (t : B = r^2*(B+D)) (v : A + (A+B)/r = C + D/z)

include e t in
theorem second : z^2*B = r^2*D := by
  subst r
  linear_combination t + z*(1+z) * twice (k := k) B

include hz hr e s t v in
theorem slope : B = z*A := by
  have p := second e t
  have f : A + (A+B)/r = (z*A+B)/r := by
    field_simp
    subst r
    linear_combination twice (k := k) A
  have g : C + D/z = z*(z*A+B)/r^2 := by
    field_simp
    linear_combination -z * s - p
  rw [f,g] at v
  field_simp at v
  subst r
  linear_combination v - z * twice (k := k) A

include hz hr e s t v in
theorem solve : ∃ d : k, A = d*(1+1/z) ∧ B = d*(1+1/z)*z ∧
    C = d*(1+1/r) ∧ D = d*(1+1/r)*z := by
  have p := second e t
  have g := slope hz hr e s t v
  refine ⟨z*A/r,?_,?_,?_,?_⟩
  · field_simp; rw [e]; ring
  · rw [g]; field_simp; rw [e]; ring
  · field_simp
    subst r
    linear_combination -s - z*A * twice (k := k) (1 : k)
  · rw [g] at p
    field_simp
    subst r
    linear_combination -p - z^2*A * twice (k := k) (1 : k)

end LieCharTwo.MatrixScalars
