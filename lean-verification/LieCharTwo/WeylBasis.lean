import LieCharTwo.WeylBridge

namespace LieCharTwo.WeylBasis

open Module LinearMap WeylBridge

variable {k V W : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

structure Family (V : Type*) [AddCommGroup V] [Module k V] (c : Fin n → k) where
  P : Fin n → End k V
  Q : Fin n → End k V
  p : ∀ i x, P i (P i x) = c i • x
  q : ∀ i x, Q i (Q i x) = 0
  pp : ∀ i j x, P i (P j x) = P j (P i x)
  qq : ∀ i j x, Q i (Q j x) = Q j (Q i x)
  pq : ∀ i j x, P i (Q j x) = Q j (P i x) + if i = j then x else 0

variable {c : Fin n → k} (A : Family V c) (B : Family W c)

theorem pairs : FlagPairs A.P A.Q := fun i j _ x => ⟨A.pp i j x,A.pq i j x⟩

def op : Fin n ⊕ Fin n → End k V := Sum.elim A.P A.Q

theorem qp (i j : Fin n) (x : V) :
    A.Q j (A.P i x) = A.P i (A.Q j x) + if i = j then x else 0 := by
  rw [A.pq,add_assoc,PencilElimination.twice (k := k),add_zero]

theorem square (i : Fin n ⊕ Fin n) :
    ∃ r : k, (∀ x, op A i (op A i x) = r • x) ∧ ∀ x, op B i (op B i x) = r • x := by
  cases i with
  | inl i => exact ⟨c i,A.p i,B.p i⟩
  | inr i => exact ⟨0,fun x => (A.q i x).trans (zero_smul _ _).symm,
      fun x => (B.q i x).trans (zero_smul _ _).symm⟩

theorem commute (i j : Fin n ⊕ Fin n) :
    ∃ r : k, (∀ x, op A i (op A j x) = op A j (op A i x) + r • x) ∧
      ∀ x, op B i (op B j x) = op B j (op B i x) + r • x := by
  rcases i with i|i <;> rcases j with j|j
  · exact ⟨0,by simp only [zero_smul,add_zero]; exact A.pp i j,
      by simp only [zero_smul,add_zero]; exact B.pp i j⟩
  · refine ⟨if i = j then 1 else 0,?_,?_⟩
    · simpa only [ite_smul,one_smul,zero_smul] using A.pq i j
    simpa only [ite_smul,one_smul,zero_smul] using B.pq i j
  · refine ⟨if j = i then 1 else 0,?_,?_⟩
    · simpa only [ite_smul,one_smul,zero_smul] using qp A j i
    simpa only [ite_smul,one_smul,zero_smul] using qp B j i
  exact ⟨0,by simp only [zero_smul,add_zero]; exact A.qq i j,
    by simp only [zero_smul,add_zero]; exact B.qq i j⟩

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem equivalent [IsAlgClosed k] (d : finrank k V = 2^n) (e : finrank k W = 2^n) :
    ∃ U : V ≃ₗ[k] W, (∀ i x, U (A.P i x) = B.P i (U x)) ∧ ∀ i x, U (A.Q i x) = B.Q i (U x) := by
  letI : Nontrivial V := finrank_pos_iff.mp (by rw [d]; positivity : 0 < finrank k V)
  let E := LinearEquiv.ofFinrankEq V W (d.trans e.symm)
  have init : ∃ f : V →ₗ[k] W, f ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    refine ⟨E.toLinearMap,fun u => hx (E.injective ?_)⟩
    rw [map_zero]
    exact LinearMap.congr_fun u x
  obtain ⟨f,nz,h⟩ := WeylBridge.exist (op A) (op B) init (square A B) (commute A B)
  have stable (i) (x : V) (m : x ∈ ker f) : op A i x ∈ ker f := by
    rw [mem_ker,show f _ = _ from h i x,mem_ker.mp m,map_zero]
  have b := WeylBridge.bijective (pairs A) d nz e (fun i => stable (.inl i)) (fun i => stable (.inr i))
  exact ⟨LinearEquiv.ofBijective f b,fun i => h (.inl i),fun i => h (.inr i)⟩

end LieCharTwo.WeylBasis
