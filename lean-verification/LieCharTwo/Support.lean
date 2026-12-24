import LieCharTwo.Odd

namespace LieCharTwo.Frame

open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
variable (T : Frame k L n)

/-- The nonzero weights outside a coordinate hyperplane. -/
def outside (i : Fin n) : Submodule k L := ⨆ a : Index n, ⨆ (_ : a i = 1), T.X a

theorem outside_eq (i : Fin n) :
    T.outside i = LinearMap.ker ((T.op i).toLinearMap - LinearMap.id) := by
  have h (x : L) : x ∈ LinearMap.ker ((T.op i).toLinearMap - LinearMap.id) ↔ T.op i x = x :=
    sub_eq_zero
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun ha => ?_
    intro x hx
    apply (h x).mpr
    simpa [ha] using hx i
  · intro x hx
    have g : ∀ y : L, T.op i y ∈ T.outside i := by
      intro y
      have hy : y ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
      refine Submodule.iSup_induction T.X (motive := fun z => T.op i z ∈ T.outside i) hy ?_ ?_ ?_
      · intro a y hy
        have e : T.op i y = scalar k (a i) • y := hy i
        have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases bit (a i) with ha | ha
        · simp [e, ha]
        · rw [e, ha, map_one, one_smul]
          exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha hy)
      · simp
      · intro u v hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
    exact (h x).mp hx ▸ g x

theorem outside_generates [LieAlgebra.IsSimple k L] (i : Fin n) :
    T.outside i ⊔ brackets (T.outside i) = ⊤ := by
  rw [T.outside_eq]
  exact idempotent_span (T.op i) (T.independent.ne_zero i) (T.idem i)

theorem outside_faithful [LieAlgebra.IsSimple k L] (i : Fin n) {x : L}
    (h : ∀ w ∈ T.outside i, ⁅x, w⁆ = 0) : x = 0 :=
  odd_faithful _ (T.outside_generates i) h

noncomputable def support : Finset (Index n) :=
  (Finset.univ.erase 0).filter fun a => T.mult a ≠ 0

variable [FiniteDimensional k L]

theorem mem_support (a : Index n) : a ∈ T.support ↔ a ≠ 0 ∧ T.X a ≠ ⊥ := by
  simp [support, mult, Submodule.finrank_eq_zero]

theorem dim_support {d : ℕ} (h : ∀ a ∈ T.support, T.mult a = d) :
    finrank k L = finrank k T.H + T.support.card * d := by
  rw [T.dim_split, ← Finset.sum_const_nat h]
  congr 1
  unfold support
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : T.mult a = 0 <;> simp [h]

theorem dim_uniform (h : T.Uniform) {a : Index n} (ha : a ∈ T.support) :
    finrank k L = finrank k T.H + T.support.card * T.mult a := by
  apply T.dim_support
  intro b hb
  obtain ⟨ha', ha''⟩ := (T.mem_support a).mp ha
  obtain ⟨hb', hb''⟩ := (T.mem_support b).mp hb
  exact h b a hb' ha' hb'' ha''

end LieCharTwo.Frame
