import LieCharTwo.SpinPlane

namespace LieCharTwo.GradedSix

open Module LinearMap SpinPlane

variable {k E U L : Type*} [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U] [AddCommGroup L] [Module k L]
  (B : LinearMap.BilinForm k E) (nd : B.Nondegenerate) (dim : finrank k E = 4)

include nd dim in
theorem dual : ∃ e f : Fin 4 → E, ∀ i j, B (e i) (f j) = if i = j then 1 else 0 := by
  let r := Module.finBasisOfFinrankEq k E dim
  refine ⟨fun i => (B.toDual nd).symm (r.coord i),r,fun i j => ?_⟩
  change B.toDual nd ((B.toDual nd).symm (r.coord i)) (r j) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [Finsupp.single_apply]

variable (F : U →ₗ[k] E →ₗ[k] L) (Z : E →ₗ[k] L) (inj : Function.Injective Z)
  (hit : ∀ u v, ∃ y, ∀ w, F y w = Z (B v w • u + B u w • v))

include nd dim inj hit in
theorem lower : 6 ≤ finrank k (range F) := by
  obtain ⟨e,f,h⟩ := dual B nd dim
  choose y hy using fun i => hit (e (first i)) (e (second i))
  let g : Fin 6 → range F := fun i => ⟨F (y i),mem_range_self F _⟩
  have t : LinearIndependent k g := by
    apply LinearIndependent.of_comp (range F).subtype
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    change ∑ j, c j • F (y j) = 0 at hc
    have a := LinearMap.congr_fun hc (f (second i))
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,hy,LinearMap.zero_apply] at a
    simp only [← map_smul Z,← map_sum] at a
    have b := inj (a.trans (map_zero Z).symm)
    have b₁ := congrArg (fun x => B x (f (first i))) b
    have d (j : Fin 6) : B (B (e (second j)) (f (second i)) • e (first j) +
        B (e (first j)) (f (second i)) • e (second j)) (f (first i)) = if j = i then 1 else 0 := by
      rw [map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
        h,h,h,h,smul_eq_mul,smul_eq_mul]
      obtain ⟨u,v⟩ := indices j i
      split_ifs <;> simp
      all_goals tauto
    simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,d,smul_eq_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero,LinearMap.zero_apply] using b₁
  simpa using t.fintype_card_le_finrank

include nd dim inj hit in
theorem kernel (h : finrank k U = 7) (x : U) (n : x ≠ 0) (z : F x = 0) : ker F = k ∙ x := by
  have t := lower B nd dim F Z inj hit
  have a := F.finrank_range_add_finrank_ker
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ker.mpr z))
  rw [finrank_span_singleton n]
  omega

end LieCharTwo.GradedSix
