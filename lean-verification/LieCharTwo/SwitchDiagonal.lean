import LieCharTwo.SectionWeights
import LieCharTwo.FrameDimension

namespace LieCharTwo.SwitchDiagonal

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

variable (T : Frame k L n) (c : Index n → k) (s : ∀ a b, c (a+b) = c a + c b)

include s in
theorem zero : c 0 = 0 := by
  have t := s 0 0
  rw [zero_add] at t
  exact (add_left_cancel ((add_zero (c 0)).trans t)).symm

include s in
theorem realize : ∃ D ∈ Submodule.span k (Set.range T.op), ∀ a, ∀ x ∈ T.X a, D x = c a • x := by
  classical
  have aux (F : Finset (Fin n)) : ∃ D ∈ Submodule.span k (Set.range T.op),
      ∀ a, ∀ x ∈ T.X a, D x = c (∑ i ∈ F, Pi.single i (a i)) • x := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,Submodule.zero_mem _,by simp [zero c s]⟩
    | @insert i F ni ih =>
      obtain ⟨D,m,r⟩ := ih
      refine ⟨_,Submodule.add_mem _ (Submodule.smul_mem _ (c (Pi.single i 1))
        (Submodule.subset_span (show T.op i ∈ Set.range T.op from ⟨i,rfl⟩))) m,?_⟩
      intro a x h
      rw [LieDerivation.add_apply,LieDerivation.smul_apply,h i,r _ _ h,Finset.sum_insert ni,s,add_smul]
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (a i) with e|e <;> simp [e,zero c s]
  obtain ⟨D,m,r⟩ := aux Finset.univ
  refine ⟨D,m,fun a x h => ?_⟩
  have e : (∑ i : Fin n, Pi.single i (a i)) = a := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    intro i _ ne
    simp [Pi.single_apply,ne,ne.symm]
  rw [r a x h,e]

include s in
theorem span (D : LieDerivation k L L) (act : ∀ a, ∀ x ∈ T.X a, D x = c a • x) :
    D ∈ Submodule.span k (Set.range T.op) := by
  obtain ⟨A,m,g⟩ := realize T c s
  suffices D = A by rwa [this]
  apply LieDerivation.ext
  intro x
  have t : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  exact Submodule.iSup_induction T.X (motive := fun v => D v = A v) t
    (fun a v h => (act _ _ h).trans (g _ _ h).symm) (by simp)
    (by intro a b r w; rw [map_add,map_add,r,w])

variable [LieAlgebra.IsSimple k L]

theorem self (e : (envelope k L).toSubmodule ≤ Submodule.span k (Set.range T.op) ⊔ range (ad k L))
    (d : ∀ x ∈ T.H, ad k L x ∈ Submodule.span k (Set.range T.op)) : T.SelfCentralizing := by
  intro D t
  obtain ⟨A,u,B,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (e t.1)
  apply Submodule.add_mem _ u
  apply d
  intro i
  have f := t.2 i
  rw [lie_add,(FrameDimension.central T u).2,zero_add,bracket_ad] at f
  have g : T.op i x = 0 := simple_ad_injective (f.trans (map_zero _).symm)
  simp [g]

end LieCharTwo.SwitchDiagonal
