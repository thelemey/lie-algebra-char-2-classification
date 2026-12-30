import LieCharTwo.FirstPolar

namespace LieCharTwo.Transvections

open Module FirstPolar

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) (alt : B.IsAlt) (sym : ∀ u v, B u v = B v u)

def move (w : E) (r : k) : End k E := 1 + (B w).smulRight (r • w)

omit [CharP k 2] in
theorem apply (w : E) (r : k) (x : E) : move B w r x = x + (B w x * r) • w := by
  simp [move,smul_smul]

include k in
theorem twice (x : E) : x + x = 0 := by
  rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]

include alt in
theorem involution (w : E) (r : k) (x : E) : move B w r (move B w r x) = x := by
  rw [apply,apply,map_add,map_smul,alt w,smul_zero,add_zero,add_assoc,twice (k := k),add_zero]

include alt sym in
theorem isometry (w : E) (r : k) (x y : E) : B (move B w r x) (move B w r y) = B x y := by
  simp only [apply,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,alt w,
    mul_zero,add_zero,sym x w]
  rw [add_assoc,show B w y * r * B w x = B w x * r * B w y by ring,twice (k := k),add_zero]

omit [CharP k 2] in
theorem expand (D : LinearMap.BilinForm k E) (w : E) (r : k) (x : E) :
    diag D (move B w r x) = diag D x + r * (B w x * pol (diag D) x w) +
      r^2 * ((B w x)^2 * diag D w) := by
  rw [apply,FirstPolar.diagonal]
  simp only [diag,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable (R : Submodule k (E → k)) (stable : ∀ q ∈ R, ∀ w r, q ∘ move B w r ∈ R)
  {D : LinearMap.BilinForm k E} (h : diag D ∈ R)

omit [CharP k 2] in
include stable h in
theorem extract [Infinite k] {w : E} (n : diag D w ≠ 0) : (fun x => (B w x)^2) ∈ R := by
  classical
  obtain ⟨r,nr⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nr
  have t : (r^2-r) * diag D w ≠ 0 := mul_ne_zero (by
    rw [sq,← mul_sub_one]; exact mul_ne_zero nr.1 (sub_ne_zero.mpr nr.2)) n
  apply (Submodule.smul_mem_iff _ t).mp
  have a := R.sub_mem (R.sub_mem (stable _ h w r) h) (R.smul_mem r (R.sub_mem (stable _ h w 1) h))
  convert a using 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply,expand B]
  ring

include stable h in
theorem squares [Infinite k] {y : E} (n : diag D y ≠ 0) (w : E) :
    (fun x => (B w x)^2) ∈ R := by
  classical
  by_cases a : diag D w = 0
  · obtain ⟨r,nr⟩ := Infinite.exists_notMem_finset ({0,-pol (diag D) w y / diag D y} : Finset k)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nr
    have g : diag D (w + r • y) ≠ 0 := by
      have e : diag D (w+r • y) = diag D w + r * (r * diag D y + pol (diag D) w y) := by
        rw [FirstPolar.diagonal]
        simp only [diag,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
        ring
      rw [e,a,zero_add]
      exact mul_ne_zero nr.1 (fun t => nr.2 ((eq_div_iff n).mpr (eq_neg_iff_add_eq_zero.mpr t)))
    have e := R.sub_mem (extract B R stable h g) (R.smul_mem (r^2) (extract B R stable h n))
    convert e using 1
    funext x
    simp only [Pi.sub_apply,Pi.smul_apply,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,add_zero,
      mul_pow,add_sub_cancel_right]
  exact extract B R stable h a

end LieCharTwo.Transvections
