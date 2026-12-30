import LieCharTwo.ExtensionAction
import LieCharTwo.Envelope

namespace LieCharTwo.ExtensionSquare

open Module LinearMap ExtensionAction 

variable {k E : Type*} [Field k] [CharP k 2] [LieRing E] [LieAlgebra k E] (S : LieIdeal k E)

structure Witness (S : LieIdeal k E) (z : E) : Prop where
  outer : z ∉ S
  decompose : ∀ x : E, ∃ y : S, ∃ c : k, (y : E) + c • z = x
  new : ∃ f ∈ S, ∀ x : E, ⁅z,x⁆ = ⁅f,⁅f,x⁆⁆
  inner : (envelope k E).toSubmodule = range (ad k E)
  faith : Function.Injective (ad k E)

variable {z : E} (p : Witness S z)

theorem base (x : S) : act S (x : E) = ad k S x := by
  ext y
  rw [ad_apply]
  rfl

include p in
theorem injective : Function.Injective (act S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,h,s⟩ := p.new
  apply p.faith
  rw [map_zero]
  ext y
  rw [ad_apply,central S h s p.decompose hx y]
  rfl

include p in
theorem faithful : Function.Injective (ad k S) := by
  intro x y e
  apply Subtype.ext
  apply injective S p
  rwa [base,base]

include p in
theorem inside (x : E) : act S x ∈ envelope k S := by
  obtain ⟨f,h,s⟩ := p.new
  have g : act S z = square (ad k S ⟨f,h⟩) := by
    ext y
    rw [square_apply,ad_apply,ad_apply]
    exact s y
  obtain ⟨y,c,rfl⟩ := p.decompose x
  rw [map_add,map_smul,g,base]
  exact (envelope k S).add_mem (ad_mem y) ((envelope k S).smul_mem _ (square_mem (ad_mem _)))

include p in
theorem image : (envelope k S).toSubmodule = range (act S) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    change Generated D at hD
    induction hD with
    | base x => exact ⟨_,base S x⟩
    | add _ _ u v => exact (range (act S)).add_mem u v
    | smul r _ u => exact (range (act S)).smul_mem r u
    | bracket _ _ u v =>
      obtain ⟨x,rfl⟩ := u
      obtain ⟨y,rfl⟩ := v
      exact ⟨_,(ExtensionAction.bracket S x y).symm⟩
    | sq _ u =>
      obtain ⟨x,rfl⟩ := u
      have g : square (ad k E x) ∈ range (ad k E) := by rw [← p.inner]; exact square_mem (ad_mem x)
      obtain ⟨y,e⟩ := g
      refine ⟨y,?_⟩
      ext w
      have t := DFunLike.congr_fun e (w : E)
      rw [ad_apply,square_apply,ad_apply,ad_apply] at t
      exact t
  rintro _ ⟨x,rfl⟩
  exact inside S p x

include p in
theorem dimension [FiniteDimensional k E] : finrank k S + 1 = finrank k E := by
  have n : z ≠ 0 := fun u => p.outer (u.symm ▸ S.zero_mem)
  have t : S.toSubmodule ⊔ k ∙ z = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,c,rfl⟩ := p.decompose x
    exact Submodule.mem_sup.mpr ⟨_,y.property,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩
  have d : S.toSubmodule ⊓ k ∙ z = ⊥ := by
    apply bot_unique
    rintro x ⟨h,m⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
    by_cases v : c = 0
    · rw [v,zero_smul]; exact Submodule.zero_mem _
    exact (p.outer ((S.toSubmodule.smul_mem_iff v).mp h)).elim
  have r := Submodule.finrank_sup_add_finrank_inf_eq S.toSubmodule (k ∙ z)
  rw [d,t,finrank_bot,add_zero,finrank_top,finrank_span_singleton n] at r
  exact r.symm

end LieCharTwo.ExtensionSquare
