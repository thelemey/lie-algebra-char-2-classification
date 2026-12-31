import LieCharTwo.MomentScale

namespace LieCharTwo.MomentGlue

open Module LinearMap FullEight DualAxes PlaneParity PlaneCharacter PartForms MomentScale

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {T' : Frame k R 3} {q : Data T'} (t : Axes q)

theorem split : ∃ U : (alg z × minus z) ≃ₗ[k] L, ∀ x w, U (x,w) = (x : L) + (w : L) := by
  let F : (alg z × minus z) →ₗ[k] L := (alg z).toSubmodule.subtype.coprod (minus z).subtype
  have g : Function.Surjective F := by
    intro x
    have e : x ∈ plus z ⊔ minus z := by rw [(complement z).sup_eq_top]; trivial
    obtain ⟨y,m,w,n,r⟩ := Submodule.mem_sup.mp e
    exact ⟨(⟨y,m⟩,⟨w,n⟩),r⟩
  have d : finrank k (alg z × minus z) = finrank k L := by
    have a : finrank k (alg z) = 26 := (dimensions z).1
    rw [Module.finrank_prod,a,(dimensions z).2,T.dim_full p.full,z.dim]; decide
  exact ⟨LinearEquiv.ofBijective F
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mpr g,g⟩,fun _ _ => rfl⟩

variable (E : alg z ≃ₗ⁅k⁆ alg t) (U : minus z ≃ₗ[k] minus t)

theorem assemble (h : Intertwines z t E U)
    (m : ∀ x y, E (moment z x y) = moment t (U x) (U y)) : Nonempty (L ≃ₗ⁅k⁆ R) := by
  obtain ⟨a,r⟩ := split z
  obtain ⟨b,s⟩ := split t
  let F := (a.symm.trans (E.toLinearEquiv.prodCongr U)).trans b
  have sum (x : alg z) (u : minus z) : F ((x : L)+(u : L)) = (E x : R)+(U u : R) := by
    rw [← r]
    change b ((E.toLinearEquiv.prodCongr U) (a.symm (a (x,u)))) = _
    rw [a.symm_apply_apply]
    exact s _ _
  have f (x : alg z) : F x = (E x : R) := by simpa using sum x 0
  have g (u : minus z) : F u = (U u : R) := by simpa using sum 0 u
  have ee (x y : alg z) : F ⁅(x : L),(y : L)⁆ = ⁅(E x : R),(E y : R)⁆ :=
    (f ⁅x,y⁆).trans (congrArg Subtype.val (LieHom.map_lie E.toLieHom x y))
  have eo (x : alg z) (u : minus z) : F ⁅(x : L),(u : L)⁆ = ⁅(E x : R),(U u : R)⁆ :=
    (g (act z x u)).trans (congrArg Subtype.val (h x u))
  have oo (u v : minus z) : F ⁅(u : L),(v : L)⁆ = ⁅(U u : R),(U v : R)⁆ :=
    (f (moment z u v)).trans (congrArg Subtype.val (m u v))
  have valid (v w : L) : F ⁅v,w⁆ = ⁅F v,F w⁆ := by
    obtain ⟨⟨x,u⟩,rfl⟩ := a.surjective v
    obtain ⟨⟨y,l⟩,rfl⟩ := a.surjective w
    rw [r,r,sum,sum]
    simp only [add_lie,lie_add,map_add,ee,eo,oo]
    rw [← lie_skew (u : L) (y : L),map_neg,eo,lie_skew]
  exact ⟨{ F with map_lie' := by intros; apply valid }⟩

theorem recover [IsAlgClosed k] (irr : ProportionalForms.Irreducible (fun x => act z x))
    (h : Intertwines z t E U) : Nonempty (L ≃ₗ⁅k⁆ R) := by
  obtain ⟨V,e,m⟩ := align z t E U irr h
  exact assemble z t E V e m

end LieCharTwo.MomentGlue
