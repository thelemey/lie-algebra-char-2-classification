import LieCharTwo.DirectionRank

namespace LieCharTwo.DirectionGlue

open Module LinearMap

variable {k V I : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [AddCommGroup I] (v : I → V) (χ : I → V →ₗ[k] k) (a : I)

/-- A different symmetrization is allowed on each triangle through a. -/
def Local : Prop :=
  ∀ i j, i ≠ 0 → i ≠ a → j ≠ 0 → j ≠ a →
    ∃ r s t : k, r ≠ 0 ∧ r * χ i (v a) = s * χ a (v i) ∧ r * χ j (v a) = t * χ a (v j) ∧
      s * χ j (v i) = t * χ i (v j)

variable (nz : a ≠ 0) (z : v 0 = 0) (d : ∀ i, χ i (v i) = 0)
  (c : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → χ j (v i) ≠ 0)
  (g : ∀ i j x, χ (i+j) x = χ i x + χ j x) (t : Local v χ a)
  (sep : ∀ x ∈ Submodule.span k (Set.range v), (∀ i, χ i x = 0) → x = 0)

noncomputable def factor (i : I) : k := by
  classical
  exact if i = 0 ∨ i = a then (1 : k) else χ i (v a) / χ a (v i)

noncomputable def h (i : I) := factor v χ a i • v i

omit [CharP k 2] in
include nz c in
theorem nonzero (i : I) : factor v χ a i ≠ 0 := by
  classical
  unfold factor
  split
  · exact one_ne_zero
  rename_i e
  obtain ⟨f,w⟩ := not_or.mp e
  exact div_ne_zero (c a i nz f w.symm) (c i a f nz w)

omit [CharP k 2] in
include nz c in
theorem span : Submodule.span k (Set.range (h v χ a)) = Submodule.span k (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have m := Submodule.smul_mem (Submodule.span k (Set.range (h v χ a))) (factor v χ a i)⁻¹
    (Submodule.subset_span (show h v χ a i ∈ Set.range (h v χ a) from ⟨i,rfl⟩))
  rwa [h,inv_smul_smul₀ (nonzero v χ a nz c i)] at m

omit [CharP k 2] in
include nz z c g t in
theorem symmetry (i j : I) : χ j (h v χ a i) = χ i (h v χ a j) := by
  classical
  have zero (x : V) : χ 0 x = 0 := by
    have e := g 0 0 x
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  have f (i : I) (n : i ≠ 0) (m : i ≠ a) :
      factor v χ a i * χ a (v i) = χ i (v a) := by
    rw [factor,if_neg (not_or.mpr ⟨n,m⟩),div_mul_cancel₀ _ (c i a n nz m)]
  by_cases u : i = 0
  · subst i; rw [h,z,smul_zero,map_zero,zero]
  by_cases w : j = 0
  · subst j; rw [zero,h v χ a 0,z,smul_zero,map_zero]
  simp only [h,map_smul,smul_eq_mul]
  have e : factor v χ a a = 1 := by simp [factor]
  by_cases y : i = a
  · subst i
    by_cases q : j = a
    · rw [q]
    rw [e,one_mul,f j w q]
  by_cases b : j = a
  · subst j; rw [e,one_mul,f i u y]
  obtain ⟨r,s,l,n,p,q,m⟩ := t i j u y w b
  have x : r * factor v χ a i = s := by
    apply mul_right_cancel₀ (c i a u nz y)
    rw [mul_assoc,f i u y,p]
  have v' : r * factor v χ a j = l := by
    apply mul_right_cancel₀ (c j a w nz b)
    rw [mul_assoc,f j w b,q]
  apply mul_left_cancel₀ n
  rw [← mul_assoc,← mul_assoc r (factor v χ a j),x,v',m]

omit [CharP k 2] in
include nz z c g t sep in
theorem add (i j : I) : h v χ a (i+j) = h v χ a i + h v χ a j := by
  have m (i) : h v χ a i ∈ Submodule.span k (Set.range v) := by
    rw [← span v χ a nz c]
    exact Submodule.subset_span ⟨i,rfl⟩
  apply sub_eq_zero.mp
  apply sep _ (Submodule.sub_mem _ (m _) (Submodule.add_mem _ (m _) (m _)))
  intro u
  rw [map_sub,map_add,symmetry v χ a nz z c g t (i+j),g,
    symmetry v χ a nz z c g t i u,symmetry v χ a nz z c g t j u,sub_self]

include nz z d c g t sep in
theorem even [Fintype I] [FiniteDimensional k V] : Even (finrank k (Submodule.span k (Set.range v))) := by
  rw [← span v χ a nz c]
  apply DirectionRank.rank _ χ (fun i j => symmetry v χ a nz z c g t j i)
  · intro i; rw [h,map_smul,d,smul_zero]
  intro x m; rw [span v χ a nz c] at m; exact sep x m

end LieCharTwo.DirectionGlue
