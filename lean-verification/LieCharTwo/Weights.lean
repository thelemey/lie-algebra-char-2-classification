import LieCharTwo.Frame

namespace LieCharTwo

open Module

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

omit [CharP k 2] in
theorem simple_ad_injective [LieAlgebra.IsSimple k L] : Function.Injective (ad k L) := by
  have hc : LieAlgebra.center k L = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieAlgebra.center k L) with h | h
    · exact h
    · exact False.elim (LieAlgebra.IsSimple.non_abelian k
        ((LieAlgebra.isLieAbelian_iff_center_eq_top k L).mpr h))
  intro x y he
  have hz : x - y ∈ LieAlgebra.center k L := by
    apply (LieModule.mem_maxTrivSubmodule k L L _).mpr
    intro z
    rw [← lie_skew, ← ad_apply (k := k), map_sub, he, sub_self]
    simp
  rw [hc] at hz
  exact sub_eq_zero.mp hz

theorem rank_unique {m : ℕ} (h : HasRank k L n) (g : HasRank k L m) : n = m :=
  le_antisymm (g.2 n h.1) (h.2 m g.1)

namespace Frame
variable (T : Frame k L n)

theorem H_eq : T.H = weight T.op 0 := by
  unfold H X
  simp
  rfl

theorem bracket_mem {a b : Index n} {x y : L} (hx : x ∈ T.X a) (hy : y ∈ T.X b) :
    ⁅x, y⁆ ∈ T.X (a + b) := by
  intro i
  rw [LieDerivation.apply_lie_eq_add, hx i, hy i, lie_smul, smul_lie]
  simp only [Pi.add_apply, map_add, add_smul, add_comm]

theorem same_mem_H {a : Index n} {x y : L} (hx : x ∈ T.X a) (hy : y ∈ T.X a) :
    ⁅x, y⁆ ∈ T.H := by
  rw [H_eq]
  exact same_weight hx hy

theorem C_abelian [LieAlgebra.IsSimple k L] (hz : T.H = ⊥)
    {D B : LieDerivation k L L} (hD : D ∈ T.C) (hB : B ∈ T.C) : ⁅D, B⁆ = 0 := by
  rw [H_eq] at hz
  exact centralizer_abelian simple_ad_injective hz hD.1 hD.2 hB.2

theorem weight_in_envelope [LieAlgebra.IsSimple k L] {a : Index n} (ha : a ≠ 0)
    (D : LieDerivation k L L) :
    (D ∈ envelope k L ∧ ∀ i, ⁅T.op i, D⁆ = scalar k (a i) • D) ↔
    ∃ x ∈ T.X a, ad k L x = D := by
  apply weight_iff simple_ad_injective
  intro h
  apply ha
  funext i
  apply (scalar k).injective
  rw [Pi.zero_apply, map_zero]
  exact congrFun h i

/-- Split the still unprocessed coordinates of a simultaneous eigenvector. -/
theorem span_weights : (⨆ a, T.X a) = ⊤ := by
  have split : ∀ s : Finset (Fin n), ∀ (a : Index n) (x : L),
      (∀ j, j ∉ s → T.op j x = scalar k (a j) • x) → x ∈ ⨆ b, T.X b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a x h
      exact Submodule.mem_iSup_of_mem a (show x ∈ T.X a from fun j => h j (by simp))
    | @insert i s _ ih =>
      intro a x h
      have hx (j : Fin n) (hj : j ∉ s) (hji : j ≠ i) := h j (by simp [hj, hji])
      have u : T.op i x ∈ ⨆ b, T.X b := by
        apply ih (Function.update a i 1)
        intro j hj
        by_cases hji : j = i
        · subst j; simp [T.idem]
        · rw [Function.update_of_ne hji, T.commute, hx j hj hji, map_smul]
      have v : x - T.op i x ∈ ⨆ b, T.X b := by
        apply ih (Function.update a i 0)
        intro j hj
        by_cases hji : j = i
        · subst j; simp [T.idem]
        · rw [Function.update_of_ne hji, map_sub, T.commute j i, hx j hj hji, map_smul, smul_sub]
      simpa using (⨆ b, T.X b).add_mem v u
  exact top_unique fun x _ => split Finset.univ 0 x (by simp)

/-- A linear operator fixing one summand and killing all different weights. -/
theorem selector (a : Index n) :
    ∃ P : L →ₗ[k] L, (∀ x ∈ T.X a, P x = x) ∧
      ∀ b : Index n, b ≠ a → ∀ x ∈ T.X b, P x = 0 := by
  have step : ∀ s : Finset (Fin n), ∃ P : L →ₗ[k] L,
      (∀ x ∈ T.X a, P x = x) ∧ ∀ b : Index n, (∃ i ∈ s, b i ≠ a i) →
        ∀ x ∈ T.X b, P x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, fun _ _ => rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨P, fixP, killP⟩ := ih
      let Q : L →ₗ[k] L := if a i = 0 then LinearMap.id - (T.op i).toLinearMap
                          else (T.op i).toLinearMap
      have bit (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide
      have evalQ (b : Index n) (x : L) (hx : x ∈ T.X b) :
          Q x = if b i = a i then x else 0 := by
        have h : T.op i x = scalar k (b i) • x := hx i
        rcases bit (a i) with ha | ha <;> rcases bit (b i) with hb | hb <;>
          simp [Q, ha, hb, h]
      refine ⟨P.comp Q, ?_, ?_⟩
      · intro x hx
        rw [LinearMap.comp_apply, evalQ a x hx, ite_eq_left rfl, fixP x hx]
      · rintro b ⟨j, hj, hj'⟩ x hx
        rw [LinearMap.comp_apply, evalQ b x hx]
        split_ifs with h
        · have hs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction)
          exact killP b ⟨j, hs, hj'⟩ x hx
        · exact map_zero P
  obtain ⟨P, h, g⟩ := step Finset.univ
  refine ⟨P, h, fun b hb => g b ?_⟩
  by_contra! h'
  exact hb (funext fun i => h' i (Finset.mem_univ _))

theorem independent_weights : iSupIndep T.X := by
  rw [iSupIndep_def]
  intro a
  obtain ⟨P, h, g⟩ := T.selector a
  have hle : (⨆ b, ⨆ (_ : b ≠ a), T.X b) ≤ LinearMap.ker P :=
    iSup_le fun b => iSup_le fun hb => fun x hx => g b hb x hx
  rw [Submodule.disjoint_def]
  intro x hx hy
  exact (h x hx).symm.trans (LinearMap.mem_ker.mp (hle hy))

theorem directSum : DirectSum.IsInternal T.X :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_weights T.span_weights

variable [FiniteDimensional k L]

theorem dim_sum : finrank k L = ∑ a, T.mult a := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap T.X) T.directSum
  exact e.finrank_eq.symm.trans (Module.finrank_directSum k fun a => ↥(T.X a))

theorem dim_split : finrank k L = finrank k T.H +
    ∑ a ∈ Finset.univ.erase (0 : Index n), T.mult a := by
  rw [T.dim_sum, ← Finset.sum_erase_add _ T.mult (Finset.mem_univ 0), add_comm]
  rfl

theorem dim_full {d : ℕ} (h : T.Full d) :
    finrank k L = finrank k T.H + (2^n - 1)*d := by
  rw [T.dim_split, Finset.sum_const_nat (m := d)
    (fun a ha => h.2 a (Finset.mem_erase.mp ha).1),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Index, ZMod.card]

end Frame
end LieCharTwo
