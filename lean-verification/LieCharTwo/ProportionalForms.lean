import Mathlib

namespace LieCharTwo.ProportionalForms

open Module LinearMap

variable {k V W I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V]

def Irreducible (A : I → End k V) : Prop :=
  ∀ M : Submodule k V, (∀ i, ∀ x ∈ M, A i x ∈ M) → M = ⊥ ∨ M = ⊤

def Adj (A : I → End k V) (B : LinearMap.BilinForm k V) : Prop :=
  ∀ i x y, B (A i x) y = B x (A i y)

theorem scalar [IsAlgClosed k] [Nontrivial V] {A : I → End k V} (h : Irreducible A)
    (D : End k V) (comm : ∀ i x, D (A i x) = A i (D x)) : ∃ c : k, ∀ x, D x = c • x := by
  obtain ⟨c,e⟩ := D.exists_eigenvalue
  have t : D.eigenspace c = ⊤ := by
    refine (h _ ?_).resolve_left (Module.End.hasEigenvalue_iff.mp e)
    intro i x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [comm,hx,map_smul]
  exact ⟨c,fun x => Module.End.mem_eigenspace_iff.mp (by rw [t]; trivial)⟩

def pull (B : LinearMap.BilinForm k W) (U : V ≃ₗ[k] W) : LinearMap.BilinForm k V :=
  LinearMap.mk₂ k (fun x y => B (U x) (U y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem compare [IsAlgClosed k] [Nontrivial V] {A : I → End k V} (h : Irreducible A)
    {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (b : B.Nondegenerate) (c : C.Nondegenerate) (g : Adj A B)
    (U : V ≃ₗ[k] W) (r : ∀ i x y, C (U (A i x)) (U y) = C (U x) (U (A i y))) :
    ∃ a : k, a ≠ 0 ∧ ∀ x y, C (U x) (U y) = a * B x y := by
  let D : End k V := (B.toDual b).symm.toLinearMap.comp (pull C U)
  have f (x y : V) : B (D x) y = C (U x) (U y) :=
    DFunLike.congr_fun ((B.toDual b).apply_symm_apply (pull C U x)) y
  have m (i : I) (x : V) : D (A i x) = A i (D x) := by
    apply sub_eq_zero.mp
    apply b.1
    intro y
    rw [map_sub,LinearMap.sub_apply,g i,f,f,r,sub_self]
  obtain ⟨a,e⟩ := scalar h D m
  have s (x y : V) : C (U x) (U y) = a * B x y := by rw [← f,e,map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine ⟨a,?_,s⟩
  intro u
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  apply n
  apply U.injective
  rw [map_zero]
  apply c.1
  intro y
  obtain ⟨y,rfl⟩ := U.surjective y
  rw [s,u,zero_mul]

theorem simple {L : Type*} [LieRing L] [LieAlgebra k L] [LieAlgebra.IsSimple k L] :
    Irreducible (fun x : L => (LieAlgebra.ad k L x : End k L)) := by
  intro M h
  let J : LieIdeal k L := { M with lie_mem := fun {x y} hy => h x y hy }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J with e|e
  · exact Or.inl (congrArg (fun I : LieIdeal k L => I.toSubmodule) e)
  exact Or.inr (congrArg (fun I : LieIdeal k L => I.toSubmodule) e)

end LieCharTwo.ProportionalForms
