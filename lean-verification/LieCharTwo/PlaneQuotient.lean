import LieCharTwo.PlaneSection

namespace LieCharTwo.PlaneQuotient

open Module FanoDirections PencilLabels PencilTwist PencilSwitch PencilTable SpecialSizes SpecialIdeal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} {t : L}

variable {Q : Type*} [LieRing Q] [LieAlgebra k Q] (f : L →ₗ[k] Q)

structure Image (t : L) (f : L →ₗ[k] Q) : Prop where
  onto : ∀ u, ∃ x ∈ central k t, f x = u
  lie : ∀ x ∈ central k t, ∀ y ∈ central k t, f ⁅x,y⁆ = ⁅f x,f y⁆
  kill : f t = 0

omit [FiniteDimensional k L] [CharP k 2] in
theorem project (J : LieIdeal k (central k t)) (ht : ∀ h : t ∈ central k t, (⟨t,h⟩ : central k t) ∈ J) :
    ∃ f : L →ₗ[k] ((central k t) ⧸ J), Image t f ∧
      ∀ x : L, ∀ h : x ∈ central k t, f x = 0 ↔ (⟨x,h⟩ : central k t) ∈ J := by
  obtain ⟨f,e⟩ := LinearMap.exists_extend (p := (central k t).toSubmodule) J.mkQ.toLinearMap
  have en (x : central k t) : f x = J.mkQ x := DFunLike.congr_fun e x
  have eq (x : L) (h : x ∈ central k t) : f x = 0 ↔ (⟨x,h⟩ : central k t) ∈ J := by
    rw [en ⟨x,h⟩]
    exact Submodule.Quotient.mk_eq_zero J.toSubmodule
  refine ⟨f,⟨?_,?_,?_⟩,eq⟩
  · intro u
    obtain ⟨x,hx⟩ := J.toSubmodule.mkQ_surjective u
    exact ⟨x,x.property,(en x).trans hx⟩
  · intro x hx y hy
    rw [en ⟨x,hx⟩,en ⟨y,hy⟩,← LieHom.map_lie]
    exact en ⁅(⟨x,hx⟩ : central k t),(⟨y,hy⟩ : central k t)⁆
  have u : t ∈ central k t := SpecialSizes.mem.mpr (by rw [lie_self,zero_smul])
  exact (eq t u).mpr (ht u)

variable (m : Image t f)

omit [FiniteDimensional k L] [CharP k 2] in
include G m in
theorem squares (u : Q) : ∃ v : Q, ∀ w : Q, ⁅u,⁅u,w⁆⁆ = ⁅v,w⁆ := by
  obtain ⟨x,hx,rfl⟩ := m.onto u
  have qx : G.sqr x ∈ central k t := by
    have e : ⁅t,x⁆ = (0 : k) • x := SpecialSizes.mem.mp hx
    apply SpecialSizes.mem.mpr
    rw [← lie_skew,G.restricted,← lie_skew x t,e,zero_smul,neg_zero,lie_zero,neg_zero,zero_smul]
  refine ⟨f (G.sqr x),?_⟩
  intro w
  obtain ⟨y,hy,rfl⟩ := m.onto w
  rw [← m.lie x hx y hy,← m.lie x hx _ ((central k t).lie_mem hx hy),← G.restricted,m.lie _ qx y hy]

end LieCharTwo.PlaneQuotient
