import Mathlib

namespace LieCharTwo.TableSum

open Module LinearMap

variable {k L R I : Type*} [DecidableEq I] [Field k] [AddCommGroup L] [Module k L] [AddCommGroup R] [Module k R]
  {W : I → Submodule k L} {V : I → Submodule k R} (p : DirectSum.IsInternal W)
  (q : DirectSum.IsInternal V) (F : I → L →ₗ[k] R)

noncomputable def total : L →ₗ[k] R :=
  (DirectSum.toModule k I R (fun j => F j ∘ₗ (W j).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) p).symm.toLinearMap

theorem on_weight {x : L} {a : I} (hx : x ∈ W a) : total p F x = F a x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) p
  have b : e.symm x = DirectSum.of (fun i => ↥(W i)) a ⟨x,hx⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W a ⟨x,hx⟩).symm
  unfold total
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,b]
  exact DirectSum.toModule_lof k (φ := fun j => F j ∘ₗ (W j).subtype) a ⟨x,hx⟩

include p q in
theorem glue [FiniteDimensional k L] [FiniteDimensional k R] (dim : finrank k L = finrank k R)
    (σ : I → I) (s : Function.Surjective σ) (h : ∀ a, (W a).map (F a) = V (σ a)) :
    ∃ U : L ≃ₗ[k] R, ∀ a, ∀ x ∈ W a, U x = F a x := by
  have b : (⨆ i, V i) ≤ range (total p F) := by
    apply iSup_le
    intro i
    obtain ⟨a,rfl⟩ := s i
    rw [← h]
    rintro y ⟨x,hx,rfl⟩
    exact ⟨x,on_weight p F hx⟩
  rw [((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mp q).2] at b
  have r := range_eq_top.mp (top_unique b)
  exact ⟨LinearEquiv.ofBijective (total p F)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr r,r⟩,fun _ _ hx => on_weight p F hx⟩

include p in
theorem test (f : L →ₗ[k] R) (h : ∀ a, ∀ x ∈ W a, f x = 0) : ∀ x, f x = 0 := by
  have b : (⨆ i, W i) ≤ ker f := iSup_le fun a x hx => mem_ker.mpr (h a x hx)
  rw [((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp p).2] at b
  exact fun x => mem_ker.mp (b (show x ∈ (⊤ : Submodule k L) from trivial))

end LieCharTwo.TableSum
