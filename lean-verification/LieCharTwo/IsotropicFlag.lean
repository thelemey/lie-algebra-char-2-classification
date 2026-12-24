import Mathlib

namespace LieCharTwo
open Module LinearMap
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A common filtration strictly lowered by every member of N. -/
def StrictFamily (N : ι → End k V) : Prop :=
  ∃ S : ℕ → Submodule k V, S 0 = ⊥ ∧ (∃ n, S n = ⊤) ∧
    ∀ n t x, x ∈ S (n+1) → N t x ∈ S n

variable {N : ι → End k V} {B : LinearMap.BilinForm k V}

theorem StrictFamily.step (h : StrictFamily N) {P U : Submodule k V}
    (hp : ∀ t, ∀ x ∈ P, N t x ∈ P) (hlt : ¬ P ≤ U) :
    ∃ x ∈ P, x ∉ U ∧ ∀ t, N t x ∈ U := by
  obtain ⟨S,hs,⟨n,hn⟩,hl⟩ := h
  suffices ∀ i, ¬ P ⊓ S i ≤ U → ∃ x ∈ P, x ∉ U ∧ ∀ t, N t x ∈ U by
    exact this n (by simpa [hn])
  intro i
  induction i with
  | zero => simp [hs]
  | succ i ih =>
    intro hn'
    by_cases g : P ⊓ S i ≤ U
    · obtain ⟨x,⟨a,b⟩,c⟩ := Set.not_subset.mp hn'
      exact ⟨x,a,c,fun t => g ⟨hp t x a, hl i t x b⟩⟩
    · exact ih g

variable [FiniteDimensional k V]

/-- Construct the isotropic flag one vector at a time. Only the upper half of
its pairing matrix with the partners is needed in Note 22. -/
theorem StrictFamily.flag (h : StrictFamily N) (ha : B.IsAlt) (hb : B.Nondegenerate)
    (hs : ∀ t x y, B (N t x) y = B x (N t y))
    (m : ℕ) (hm : 2*m ≤ finrank k V + 1) :
    ∃ (U : Submodule k V) (e f : Fin m → V), finrank k U = m ∧ U ≤ B.orthogonal U ∧
      (∀ t, ∀ x ∈ U, N t x ∈ U) ∧ (∀ i, e i ∈ U) ∧
      ∀ i j : Fin m, i ≤ j → B (e i) (f j) = (if i = j then 1 else 0) ∧
        ∀ t, B (N t (e i)) (f j) = 0 := by
  induction m with
  | zero => exact ⟨⊥, Fin.elim0, Fin.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨U,e,f,hd,hu,hn,he,hf⟩ := ih (by omega)
    have hp (t) (x) (hx : x ∈ B.orthogonal U) : N t x ∈ B.orthogonal U := by
      intro y hy
      change B y (N t x) = 0
      rw [← hs]; exact hx _ (hn t y hy)
    have hlt : ¬ B.orthogonal U ≤ U := by
      intro g
      have l := Submodule.finrank_mono g
      have eq := LinearMap.BilinForm.finrank_add_finrank_orthogonal ha.isRefl U
      omega
    obtain ⟨x,hx,hxu,low⟩ := h.step hp hlt
    obtain ⟨y,hy,hxy⟩ : ∃ y ∈ B.orthogonal U, B x y ≠ 0 := by
      by_contra! no
      apply hxu
      rw [← LinearMap.BilinForm.orthogonal_orthogonal hb ha.isRefl U]
      exact fun y hy => ha.isRefl.eq_iff.mp (no y hy)
    let z := (B x y)⁻¹ • y
    have hz : z ∈ B.orthogonal U := Submodule.smul_mem _ _ hy
    have hxz : B x z = 1 := by simp [z, hxy]
    let W := U ⊔ k ∙ x
    have inc : U ≤ W := le_sup_left
    have wx : x ∈ W := le_sup_right (b := k ∙ x) (Submodule.mem_span_singleton_self x)
    have iso : W ≤ B.orthogonal W := by
      have aux (v : V) (hv : v ∈ B.orthogonal U) (hvx : B x v = 0) : v ∈ B.orthogonal W := by
        have le : W ≤ ker (B v) := sup_le (fun u h => ha.isRefl.eq_iff.mp (hv u h))
          (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (ha.isRefl.eq_iff.mp hvx))
        exact fun u h => ha.isRefl.eq_iff.mp (le h)
      exact sup_le (fun u h => aux u (hu h) (ha.isRefl.eq_iff.mp (hx u h)))
        (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (aux x hx (ha.self_eq_zero x)))
    refine ⟨W,Fin.snoc e x,Fin.snoc f z, (Submodule.finrank_sup_span_singleton hxu).trans
      (by rw [hd]), iso, ?_, ?_, ?_⟩
    · intro t
      suffices W ≤ W.comap (N t) from fun _ hv => this hv
      exact sup_le (fun u h => inc (hn t u h)) (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (inc (low t)))
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using wx
      | cast i => simpa using inc (he i)
    · intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · simp [hxz]; exact fun t => hz _ (low t)
      · exact fun h => False.elim ((Fin.castSucc_lt_last _).not_ge h)
      · rename_i i
        intro _
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_eq_right (Fin.castSucc_lt_last i).ne]
        exact ⟨hz _ (he i), fun t => hz _ (hn t _ (he i))⟩
      · rename_i i j
        simpa only [Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff, Fin.castSucc_inj] using hf i j

/-- Taking the ceiling instead of the floor forces even dimension. -/
theorem StrictFamily.even (h : StrictFamily N) (ha : B.IsAlt) (hb : B.Nondegenerate)
    (hs : ∀ t x y, B (N t x) y = B x (N t y)) : Even (finrank k V) := by
  obtain ⟨U,_,_,hd,hu,_⟩ := h.flag ha hb hs ((finrank k V + 1)/2) (by omega)
  have le := Submodule.finrank_mono hu
  have eq := LinearMap.BilinForm.finrank_add_finrank_orthogonal ha.isRefl U
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hb, inf_bot_eq, finrank_bot] at eq
  exact ⟨finrank k U, by omega⟩

end LieCharTwo
