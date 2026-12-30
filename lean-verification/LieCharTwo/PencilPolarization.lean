import Mathlib

namespace LieCharTwo.PencilPolarization

open Module LinearMap

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

/- A form cannot vanish on a subspace of dimension greater than the codimension. -/
omit [CharP k 2] in
theorem pair [FiniteDimensional k V] (F : LinearMap.BilinForm k V) (nd : F.Nondegenerate)
    (M : End k V) (small : finrank k (range M) < finrank k (ker M)) :
    ∃ x ∈ ker M, ∃ y ∈ ker M, F x y ≠ 0 := by
  by_contra! h
  have sur : range M.rangeRestrict = ⊤ := by
    apply range_eq_top.mpr
    rintro ⟨x,y,rfl⟩
    exact ⟨y,rfl⟩
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective M.rangeRestrict sur
  let f : ker M →ₗ[k] Module.Dual k (range M) := g.dualMap.comp (LinearMap.comp F (ker M).subtype)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    apply nd.1
    intro y
    have e : y - g (M.rangeRestrict y) ∈ ker M := by
      have r : M.rangeRestrict (g (M.rangeRestrict y)) = M.rangeRestrict y :=
        LinearMap.congr_fun hg _
      rw [mem_ker,map_sub,sub_eq_zero]
      exact (congrArg Subtype.val r).symm
    have zero : F x.val (g (M.rangeRestrict y)) = 0 :=
      LinearMap.congr_fun (mem_ker.mp hx) (M.rangeRestrict y)
    simpa only [map_sub,zero,sub_zero] using h x.val x.property _ e
  have bound := finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at bound
  exact small.not_ge bound

omit [CharP k 2] in
theorem witness [FiniteDimensional k V] {F : LinearMap.BilinForm k V} (nd : F.Nondegenerate)
    (M : End k V) (small : finrank k (range M) < finrank k (ker M))
    (q : V → k) (polar : ∀ x y, q (x+y) = q x + q y + F x y) :
    ∃ x ∈ ker M, q x ≠ 0 := by
  obtain ⟨x,hx,y,hy,ne⟩ := pair F nd M small
  by_contra! h
  have p := polar x y
  rw [h _ ((ker M).add_mem hx hy),h _ hx,h _ hy,zero_add,zero_add] at p
  exact ne p.symm

/-- Note 207, §4. Work on K itself. Applying the polarization again to Nx
kills the term involving N, without descending quadratic forms to K/R. -/
theorem exclude [FiniteDimensional k V] (N : End k V) (F G : LinearMap.BilinForm k V)
    (nd : F.Nondegenerate) (small : finrank k (range (N^2)) < finrank k (ker (N^2)))
    (q r : V → k) (f : ∀ x y, q (x+y) = q x + q y + F x y)
    (g : ∀ x y, r (x+y) = r x + r y + G x y) {a c : k} (nc : c ≠ 0) (ac : a+c ≠ 0)
    (pencil : ∀ x y, F (N x) y = a^2 * G x y + a*(a+c) * F x y)
    (ratio : ∀ x ∈ ker (N^2), a^2 * r x = (a+c)^2 * q x) : False := by
  have e (x) (hx : x ∈ ker (N^2)) (y) (hy : y ∈ ker (N^2)) :
      F (N x) y = c*(a+c) * F x y := by
    have h := ratio _ ((ker (N^2)).add_mem hx hy)
    rw [g,f] at h
    have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    linear_combination pencil x y + h - ratio x hx - ratio y hy + a*(a+c)*F x y*ch
  obtain ⟨x,hx,y,hy,ne⟩ := pair F nd (N^2) small
  have z : N (N x) = 0 := mem_ker.mp hx
  have nx : N x ∈ ker (N^2) := by change N (N (N x)) = 0; rw [z,map_zero]
  have t := e (N x) nx y hy
  rw [z,map_zero,LinearMap.zero_apply,e x hx y hy] at t
  have nz := mul_ne_zero nc ac
  exact mul_ne_zero nz (mul_ne_zero nz ne) t.symm

variable {L R W : Type*} [AddCommGroup L] [Module k L] [AddCommGroup R] [Module k R]
  [AddCommGroup W] [Module k W]

/- Two instances of (4), with no division by the norm of y. -/
omit [CharP k 2] in
theorem compare (Y : V →ₗ[k] L) (back : L →ₗ[k] V) (Y₂ : R →ₗ[k] W) (back₂ : W →ₗ[k] R)
    (Z : V →ₗ[k] R) (Z₂ : L →ₗ[k] W) (x : V) (nx : Z x ≠ 0) {a b c d q r : k}
    (sq : back (Y x) = q • x) (sq₂ : back₂ (Y₂ (Z x)) = r • Z x)
    (f : a • Z₂ (Y x) = b • Y₂ (Z x)) (g : c • Z (back (Y x)) = d • back₂ (Z₂ (Y x))) :
    c*a*q = d*b*r := by
  apply smul_left_injective k nx
  change (c*a*q) • Z x = (d*b*r) • Z x
  rw [sq,map_smul] at g
  have t := congrArg back₂ f
  rw [map_smul,map_smul,sq₂] at t
  linear_combination (norm := module) a • g + d • t

end LieCharTwo.PencilPolarization
