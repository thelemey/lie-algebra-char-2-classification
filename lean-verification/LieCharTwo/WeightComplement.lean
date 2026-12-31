import Mathlib

namespace LieCharTwo.WeightComplement

open Module LinearMap

variable {k X : Type*} [Field k] [AddCommGroup X] [Module k X] [FiniteDimensional k X]

theorem four (B : LinearMap.BilinForm k X) (A : Submodule k X) (alt : B.IsAlt)
    (a : finrank k A = 6) (b : finrank k (B.orthogonal A) = 2) (c : B.orthogonal A ≤ A) :
    ∃ V : Submodule k X, V ≤ A ∧ finrank k V = 4 ∧ (B.restrict V).Nondegenerate := by
  let R := B.orthogonal A
  obtain ⟨S,h⟩ := R.exists_isCompl
  let V := S ⊓ A
  have v : V ≤ A := inf_le_right
  have d : Disjoint R V := h.disjoint.mono_right inf_le_left
  have e : R ⊔ V = A := by
    refine le_antisymm (sup_le c v) ?_
    intro x m
    obtain ⟨y,r,z,s,g⟩ := Submodule.mem_sup.mp (by rw [h.sup_eq_top]; trivial : x ∈ R ⊔ S)
    have l : z ∈ A := by simpa only [← g,add_sub_cancel_left] using A.sub_mem m (c r)
    exact Submodule.mem_sup.mpr ⟨y,r,z,⟨s,l⟩,g⟩
  have u := Submodule.finrank_sup_add_finrank_inf_eq R V
  have br : finrank k R = 2 := b
  rw [e,a,d.eq_bot,finrank_bot,br] at u
  refine ⟨V,v,by omega,?_⟩
  have g (x : V) (m : ∀ y, B.restrict V x y = 0) : x = 0 := by
    apply Subtype.ext
    refine Submodule.disjoint_def.mp d _ ?_ x.property
    intro y l
    rw [← e] at l
    obtain ⟨z,r,w,t,rfl⟩ := Submodule.mem_sup.mp l
    have p : B z x.val = 0 := alt.isRefl _ _ (r x.val (v x.property))
    have q : B w x.val = 0 := alt.isRefl _ _ (m ⟨w,t⟩)
    change B (z+w) x.val = 0
    rw [map_add,LinearMap.add_apply,p,q,zero_add]
  have s : (B.restrict V).IsAlt := fun x => alt.self_eq_zero x.val
  exact ⟨g,fun x m => g x fun y => s.isRefl _ _ (m y)⟩

end LieCharTwo.WeightComplement
