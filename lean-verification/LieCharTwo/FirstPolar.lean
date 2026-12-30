import Mathlib

namespace LieCharTwo.FirstPolar

open Module LinearMap

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

theorem jacobi (χ : L →ₗ[k] k) (s x u v : L) (dual : ⁅⁅x,s⁆,v⁆ = v)
    (a : χ ⁅x,⁅u,⁅s,v⁆⁆⁆ = 0) (b : χ ⁅s,⁅u,⁅x,v⁆⁆⁆ = 0) :
    χ ⁅⁅x,u⁆,⁅s,v⁆⁆ + χ ⁅⁅x,v⁆,⁅s,u⁆⁆ = χ ⁅u,v⁆ := by
  have neg (z : k) : -z = z := neg_eq_of_add_eq_zero_right (by
    rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul])
  rw [leibniz_lie,leibniz_lie x s v,dual,lie_add,map_add,map_add] at a
  rw [leibniz_lie,map_add,← lie_skew ⁅s,u⁆ ⁅x,v⁆,map_neg,neg] at b
  rw [show χ ⁅u,⁅s,⁅x,v⁆⁆⁆ = χ ⁅⁅x,v⁆,⁅s,u⁆⁆ by
    rw [← neg (χ ⁅⁅x,v⁆,⁅s,u⁆⁆)]; exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans b)] at a
  rw [← neg (χ ⁅u,v⁆)]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_assoc,add_comm (χ ⁅⁅x,v⁆,⁅s,u⁆⁆),a]

variable {E : Type*} [AddCommGroup E] [Module k E]

def diag (B : LinearMap.BilinForm k E) : E → k := fun u => B u u

def pol (q : E → k) (u v : E) := q (u+v) - q u - q v

omit [CharP k 2] in
theorem diagonal (B : LinearMap.BilinForm k E) (u v : E) :
    pol (diag B) u v = B u v + B v u := by
  simp only [pol,diag,map_add,LinearMap.add_apply]; abel

omit [CharP k 2] [Module k E] in
theorem add (q r : E → k) (u v : E) : pol (q+r) u v = pol q u v + pol r u v := by
  simp only [pol,Pi.add_apply]; abel

omit [CharP k 2] [Module k E] in
theorem scale (q : E → k) (d : k) (u v : E) : pol (d • q) u v = d * pol q u v := by
  simp only [pol,Pi.smul_apply,smul_eq_mul,mul_sub]

def pairing (χ : L →ₗ[k] k) (X Y : E →ₗ[k] L) : LinearMap.BilinForm k E :=
  LinearMap.mk₂ k (fun u v => χ ⁅X u,Y v⁆)
    (by intros; simp only [map_add,add_lie]) (by intros; simp only [map_smul,smul_lie])
    (by intros; simp only [map_add,lie_add]) (by intros; simp only [map_smul,lie_smul])

omit [CharP k 2] in
theorem value (χ : L →ₗ[k] k) (X Y : E →ₗ[k] L) (u v : E) : pairing χ X Y u v = χ ⁅X u,Y v⁆ := rfl

end LieCharTwo.FirstPolar
