import LieCharTwo.PlaneScalar

namespace LieCharTwo.PlaneIntersection

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} (p : Data T) {i j : Index n}
  (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)

variable [FiniteDimensional k L] [IsAlgClosed k]

include p a b c in
theorem contain {x : L} (m : x ∈ J T j) (z : p.χ i x = 0) : x ∈ J T i := by
  by_contra v
  let M := J T i
  have t : M.mkQ x ≠ 0 := fun h => v ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨φ,e⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton k (L ⧸ M) (M.mkQ x)) (ker_eq_bot.mpr (smul_left_injective k t))
  have g : φ (M.mkQ x) = 1 := by simpa using DFunLike.congr_fun e 1
  have r (y : L) (h : y ∈ J T i) : φ.comp M.mkQ y = 0 := by
    have u : M.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero M).mpr h
    rw [comp_apply,u,map_zero]
  obtain ⟨d,w⟩ := PlaneScalar.proportional p a b c (φ.comp M.mkQ) r
  have l := w x m
  rw [comp_apply,g,z,mul_zero] at l
  exact one_ne_zero l

include a b c in
theorem formula : J T j ⊓ ker (p.χ i) = J T i ⊓ J T j := by
  apply le_antisymm
  · intro x m; exact ⟨contain p a b c m.1 m.2,m.1⟩
  intro x m; exact ⟨m.2,diag p i x m.1⟩

include p a b c in
theorem split {x : L} (m : x ∈ J T j) (w : p.χ i x ≠ 0) :
    J T j = (J T i ⊓ J T j) ⊔ k ∙ x := by
  refine le_antisymm ?_ (sup_le inf_le_right (Submodule.span_singleton_le_iff_mem.mpr m))
  intro y l
  let d := p.χ i y / p.χ i x
  have u := (J T j).sub_mem l ((J T j).smul_mem d m)
  have f : p.χ i (y - d • x) = 0 := by unfold d; rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ w,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,⟨contain p a b c u f,u⟩,_,Submodule.mem_span_singleton.mpr ⟨d,rfl⟩,
    sub_add_cancel _ _⟩

include p a b c in
theorem drop : finrank k (J T i ⊓ J T j : Submodule k L) + 1 = finrank k (J T j) := by
  obtain ⟨x,m,g⟩ := SectionWeights.cross p b a c.symm
  have n : x ≠ 0 := fun e => g (by rw [e,map_zero])
  have d : Disjoint (J T i ⊓ J T j) (k ∙ x) := by
    apply Submodule.disjoint_def.mpr
    intro v h l
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp l
    have u := diag p i _ h.1
    rw [map_smul] at u
    rw [(smul_eq_zero.mp u).resolve_right g,zero_smul]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (J T i ⊓ J T j) (k ∙ x)
  rw [d.eq_bot,finrank_bot,add_zero,finrank_span_singleton n,← split p a b c m g] at e
  exact e.symm

include p a b c in
theorem uniform : finrank k (J T i) = finrank k (J T j) := by
  have e := drop p b a c.symm
  rw [inf_comm] at e
  exact e.symm.trans (drop p a b c)

include p a b c in
theorem size : finrank k (J T i ⊔ J T j : Submodule k L) = finrank k (J T i) + 1 := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq (J T i) (J T j)
  have e := drop p a b c
  omega

end LieCharTwo.PlaneIntersection
