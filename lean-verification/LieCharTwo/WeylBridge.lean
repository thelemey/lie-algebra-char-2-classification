import LieCharTwo.FlagPairs
import LieCharTwo.PencilElimination

namespace LieCharTwo.WeylBridge

open Module LinearMap

variable {k V W I : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (A : I → End k V) (B : I → End k W)

def Matches (f : V →ₗ[k] W) (i : I) := ∀ x, f (A i x) = B i (f x)

def step (i : I) (f : V →ₗ[k] W) := (B i).comp f + f.comp (A i)

theorem formula (i : I) (f : V →ₗ[k] W) (x : V) :
    step A B i f x = B i (f x) + f (A i x) := rfl

theorem fixed {i : I} {f : V →ₗ[k] W} (e : step A B i f = 0) : Matches A B f i := by
  intro x
  have t := LinearMap.congr_fun e x
  rw [formula,LinearMap.zero_apply] at t
  rw [← sub_eq_zero,sub_eq_add_neg,neg_eq_of_add_eq_zero_right
    (PencilElimination.twice (k := k) (B i (f x))),add_comm,t]

theorem gain (i : I) (f : V →ₗ[k] W) (c : k)
    (u : ∀ x, A i (A i x) = c • x) (v : ∀ x, B i (B i x) = c • x) :
    Matches A B (step A B i f) i := by
  intro x
  rw [formula,formula,u,map_smul,map_add,v,add_comm]

theorem keep (i j : I) (f : V →ₗ[k] W) (h : Matches A B f j) (c : k)
    (u : ∀ x, A i (A j x) = A j (A i x) + c • x)
    (v : ∀ x, B i (B j x) = B j (B i x) + c • x) :
    Matches A B (step A B i f) j := by
  intro x
  unfold Matches at h
  rw [formula,formula,h,u,v,map_add,map_smul,h,map_add,add_add_add_comm,
    PencilElimination.twice (k := k),add_zero]

theorem exist [Fintype I] (init : ∃ f : V →ₗ[k] W, f ≠ 0)
    (sq : ∀ i, ∃ c : k, (∀ x, A i (A i x) = c • x) ∧ ∀ x, B i (B i x) = c • x)
    (co : ∀ i j, ∃ c : k, (∀ x, A i (A j x) = A j (A i x) + c • x) ∧
      ∀ x, B i (B j x) = B j (B i x) + c • x) :
    ∃ f : V →ₗ[k] W, f ≠ 0 ∧ ∀ i, Matches A B f i := by
  classical
  have aux (s : Finset I) : ∃ f : V →ₗ[k] W, f ≠ 0 ∧ ∀ i ∈ s, Matches A B f i := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨f,n⟩ := init; exact ⟨f,n,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨f,n,h⟩ := ih
      by_cases e : step A B i f = 0
      · refine ⟨f,n,fun j m => ?_⟩
        rcases Finset.mem_insert.mp m with rfl|u
        · exact fixed A B e
        exact h j u
      obtain ⟨c,u,v⟩ := sq i
      refine ⟨_,e,fun j m => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact gain A B _ f c u v
      obtain ⟨b,r,t⟩ := co i j
      exact keep A B i j f (h j m) b r t
  simpa only [Finset.mem_univ,true_implies] using aux Finset.univ

variable [FiniteDimensional k V] [FiniteDimensional k W] {n : ℕ} {P Q : Fin n → End k V}
  (h : FlagPairs P Q) (d : finrank k V = 2^n)

include h d in
theorem bijective [IsAlgClosed k] {f : V →ₗ[k] W} (nz : f ≠ 0) (dim : finrank k W = 2^n)
    (p : ∀ i, ∀ x ∈ ker f, P i x ∈ ker f) (q : ∀ i, ∀ x ∈ ker f, Q i x ∈ ker f) :
    Function.Bijective f := by
  rcases h.irreducible d (ker f) p q with b|b
  · have u : Function.Injective f := ker_eq_bot.mp b
    exact ⟨u,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (d.trans dim.symm)).mp u⟩
  apply False.elim
  apply nz
  apply LinearMap.ext
  intro x
  exact mem_ker.mp (show x ∈ ker f by rw [b]; trivial)

include h d in
theorem scalar [IsAlgClosed k] (C : End k V)
    (p : ∀ i x, C (P i x) = P i (C x)) (q : ∀ i x, C (Q i x) = Q i (C x)) :
    ∃ c : k, C = c • (1 : End k V) := by
  letI : Nontrivial V := finrank_pos_iff.mp (by rw [d]; positivity : 0 < finrank k V)
  obtain ⟨c,e⟩ := C.exists_eigenvalue
  have stay (U : End k V) (g : ∀ x, C (U x) = U (C x)) :
      ∀ x ∈ C.eigenspace c, U x ∈ C.eigenspace c := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [g,hx,map_smul]
  have t := (h.irreducible d _ (fun i => stay _ (p i)) (fun i => stay _ (q i))).resolve_left
    (Module.End.hasEigenvalue_iff.mp e)
  exact ⟨c,LinearMap.ext fun x => Module.End.mem_eigenspace_iff.mp (show x ∈ C.eigenspace c by rw [t]; trivial)⟩

end LieCharTwo.WeylBridge
