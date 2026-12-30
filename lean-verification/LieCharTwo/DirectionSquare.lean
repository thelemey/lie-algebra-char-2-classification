import Mathlib

namespace LieCharTwo.DirectionSquare

open Module LinearMap

variable {k V I : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [AddCommGroup I]

/-- Compare the two decompositions (i,j) and (i+a,j+a) of the same index. -/
theorem identity {m n u v : k} (a : u ≠ 0) (b : v ≠ 0)
    (e : (n*u+m*v) * ((n+(u+v))*u+(m+(u+v))*(n+u)) =
      (n*0+m*n) * ((n+(u+v))*u+(m+(u+v))*v)) : m = n := by
  have two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have z : u*v*(m-n)^2 = 0 := by
    linear_combination e + (-m*n*u*v - m*u^2*v - m*u*v^2 - n^2*u^2 - n*u^3 - n*u^2*v) * two
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp z).resolve_left (mul_ne_zero a b)))

omit [CharP k 2] in
theorem line [FiniteDimensional k V] {U : Submodule k V} (d : finrank k U = 1) {x y : V}
    (m : x ∈ U) (n : y ∈ U) (f g : V →ₗ[k] k) : f x * g y = g x * f y := by
  by_cases z : x = 0
  · simp [z]
  have e : k ∙ x = U := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_singleton_le_iff_mem.mpr m) ((finrank_span_singleton z).trans d.symm)
  rw [← e] at n
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp n
  simp only [map_smul,smul_eq_mul]
  ring

variable [FiniteDimensional k V] (J : I → Submodule k V) (χ : I → V →ₗ[k] k)
  (two : ∀ i : I, i+i = 0)
  (dim : ∀ i, i ≠ 0 → finrank k (J i) = 1)
  (add : ∀ i j x, χ (i+j) x = χ i x + χ j x)
  (diag : ∀ i, ∀ x ∈ J i, χ i x = 0)
  (plane : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ x ∈ J i, ∀ y ∈ J j,
    χ i y • x + χ j x • y ∈ J (i+j))

include two dim add diag plane in
theorem symmetry {i j a : I} (ni : i ≠ 0) (nj : j ≠ 0) (na : a ≠ 0) (ia : i ≠ a) (ja : j ≠ a)
    {x y z : V} (hx : x ∈ J i) (hy : y ∈ J j) (hz : z ∈ J a)
    (u : χ a x = χ i z) (v : χ a y = χ j z) (nu : χ a x ≠ 0) (nv : χ a y ≠ 0) :
    χ j x = χ i y := by
  by_cases ij : i = j
  · subst j; rw [diag i x hx,diag i y hy]
  have lift (l : I) (h : l ≠ 0) (e : l ≠ a) (w : V) (m : w ∈ J l)
      (g : χ a w = χ l z) (n : χ a w ≠ 0) : w+z ∈ J (l+a) := by
    have r := plane l a h na e w m z hz
    rw [← g,← smul_add] at r
    have t := (J (l+a)).smul_mem (χ a w)⁻¹ r
    rwa [inv_smul_smul₀ n] at t
  have h (r s : I) (f : r ≠ s) : r+s ≠ 0 := fun t => f (add_right_cancel (t.trans (two s).symm))
  have p := plane (i+a) (j+a) (h _ _ ia) (h _ _ ja) (fun e => ij (add_right_cancel e))
    _ (lift i ni ia _ hx u nu) _ (lift j nj ja _ hy v nv)
  rw [add_add_add_comm,two,add_zero,add,add,map_add,map_add,map_add,map_add,
    ← u,← v,diag a z hz,add_zero,add_zero] at p
  have t := line (dim _ (h i j ij)) (plane i j ni nj ij _ hx _ hy) p (χ a) (χ i)
  simp only [map_add,map_smul,smul_eq_mul,← u,← v,diag a z hz,diag i x hx,add_zero,zero_add] at t
  apply identity (u := χ a x) (v := χ a y) nu nv
  simpa only [add_assoc,add_comm,add_left_comm,add_zero,zero_add] using t

end LieCharTwo.DirectionSquare
