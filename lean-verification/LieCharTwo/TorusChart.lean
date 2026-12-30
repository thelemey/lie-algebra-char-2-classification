import LieCharTwo.SparseChange

namespace LieCharTwo.TorusChart

open Module SparseEight SparsePairs
open PairMinor (F)

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

noncomputable abbrev tor (b : Basis Idx k L) (i : J) := b (.inl i)
noncomputable abbrev root (b : Basis Idx k L) (a : A) (i : F) := b (.inr (a,i))

noncomputable def space (b : Basis Idx k L) (a : A) := Submodule.span k (Set.range (root b a))

structure Chart (b : Basis Idx k L) : Prop where
  co : ∀ i j, ⁅tor b i,tor b j⁆ = 0
  act : ∀ a i j, ⁅tor b j,root b a i⁆ = if bit a j then root b a i else 0
  pairs : ∀ a d : A, a ≠ d → ∃ M N : Matrix F F k, M * N = 1 ∧
    ∀ i j, ∀ x ∈ space b d, ⁅⁅root b a i,root b a j⁆,x⁆ = M i j • x
  generate : ⁅root b 5 1,root b 5 5⁆ = tor b 0 ∧ ⁅root b 0 0,root b 0 2⁆ = tor b 1 ∧
    ⁅root b 1 0,root b 1 2⁆ = tor b 2 + tor b 0

variable (b : Basis Idx k L) (h : Chart b)

omit [CharP k 2] in
theorem action (g : ∀ a i j, ⁅tor b j,root b a i⁆ = if bit a j then root b a i else 0) (a : A) (j : J) {x : L} (hx : x ∈ space b a) : ⁅tor b j,x⁆ = if bit a j then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact g _ _ _
  | zero => simp
  | add v w _ _ u t => rw [lie_add,u,t]; split <;> simp
  | smul c v _ t => rw [lie_smul,t]; split <;> simp

def Tests (b : Basis Idx k L) := ∀ a d : A, a ≠ d → ∃ M N : Matrix F F k, M * N = 1 ∧
    ∀ i j, ∀ x ∈ space b d, ⁅⁅root b a i,root b a j⁆,x⁆ = M i j • x

omit [CharP k 2] in
theorem check (t : Tests b) (a d : A) (ne : a ≠ d) (x : L) (hx : x ∈ space b a) (n : x ≠ 0) :
    ∃ y ∈ space b a, ∃ c : k, c ≠ 0 ∧ ∀ v ∈ space b d, ⁅⁅x,y⁆,v⁆ = c • v := by
  obtain ⟨M,N,r,g⟩ := t a d ne
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  have t : ∃ j, ∑ i, c i * M i j ≠ 0 := by
    by_contra! p
    have z := SparseChange.separate r c p
    exact n (by rw [← e,z]; simp)
  obtain ⟨j,hj⟩ := t
  refine ⟨root b a j,Submodule.subset_span (Set.mem_range_self j),_,hj,?_⟩
  intro v hv
  rw [← e,sum_lie,sum_lie,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_lie,smul_lie,g i j v hv,smul_smul]

omit [CharP k 2] in
include h in
theorem regular (a d : A) (ne : a ≠ d) (x : L) (hx : x ∈ space b a) (n : x ≠ 0) :
    ∃ y ∈ space b a, ∃ c : k, c ≠ 0 ∧ ∀ v ∈ space b d, ⁅⁅x,y⁆,v⁆ = c • v := check b h.pairs a d ne x hx n

omit [CharP k 2] in
include h in
theorem perfect : ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆ = ⊤ := by
  let P := ⁅(⊤ : LieIdeal k L),(⊤ : LieIdeal k L)⁆
  have t (x y : L) : ⁅x,y⁆ ∈ P := (LieSubmodule.lie_le_iff _ _ _).mp le_rfl x trivial y trivial
  have a : tor b 0 ∈ P := h.generate.1 ▸ t _ _
  have d : tor b 1 ∈ P := h.generate.2.1 ▸ t _ _
  have e : tor b 2 ∈ P := by
    have g : tor b 2 + tor b 0 ∈ P := h.generate.2.2 ▸ t _ _
    simpa using P.sub_mem g a
  apply top_unique
  suffices (⊤ : Submodule k L) ≤ P.toSubmodule from fun x _ => this (Submodule.mem_top : x ∈ _)
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rcases j with i|⟨u,i⟩
  · fin_cases i
    · exact a
    · exact d
    exact e
  obtain ⟨j,z⟩ := (show ∀ u : A, ∃ j, bit u j = true by decide +kernel) u
  have eq := h.act u i j
  rw [ite_eq_left z] at eq
  show root b u i ∈ P
  rw [← eq]
  exact t _ _

end LieCharTwo.TorusChart
