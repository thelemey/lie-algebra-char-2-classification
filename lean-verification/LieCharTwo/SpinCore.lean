import LieCharTwo.WeylBasis

namespace LieCharTwo.SpinCore

open Module LinearMap WeylBasis

variable {k V W : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

structure Core (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  F : End k V
  T : End k V
  U : Fin 4 → End k V
  R : Fin 4 → End k V
  ff : ∀ x, F (F x) = x
  tt : ∀ x, T (T x) = T x
  tf : ∀ x, T (F x) = F (T x) + F x
  uf : ∀ i x, U i (F x) = F (U i x)
  rf : ∀ i x, R i (F x) = F (R i x)
  ut : ∀ i x, U i (T x) = T (U i x)
  tr : ∀ i x, T (R i x) = R i (T x) + R i x
  u : ∀ i x, U i (U i x) = 0
  r : ∀ i x, R i (R i x) = 0
  uu : ∀ i j x, U i (U j x) = U j (U i x)
  rr : ∀ i j x, R i (R j x) = R j (R i x)
  ur : ∀ i j x, U i (R j x) = R j (U i x) + if i = j then F x else 0

variable (A : Core k V) (B : Core k W)

def coeff (k : Type*) [Field k] : Fin 5 → k := Fin.cons 1 (fun _ : Fin 4 => 0)

def P : Fin 5 → End k V := Fin.cons A.F A.U
def Q : Fin 5 → End k V := Fin.cons (A.F * A.T) (fun i => A.F * A.R i)

theorem shift (i : Fin 4) (x : V) :
    A.F (A.T (A.F (A.R i x))) = A.F (A.R i (A.F (A.T x))) := by
  simp only [A.tf,A.tr,map_add,A.ff,A.rf,add_assoc,PencilElimination.twice (k := k),add_zero]

set_option maxHeartbeats 1200000 in
def family : Family V (coeff k) where
  P := P A
  Q := Q A
  p := by
    intro i x
    cases i using Fin.cases with
    | zero => change A.F (A.F x) = (1 : k) • x; rw [A.ff,one_smul]
    | succ i => change A.U i (A.U i x) = (0 : k) • x; rw [A.u,zero_smul]
  q := by
    intro i x
    cases i using Fin.cases with
    | zero =>
      change A.F (A.T (A.F (A.T x))) = 0
      rw [A.tf,A.tt,PencilElimination.twice (k := k),map_zero]
    | succ i =>
      change A.F (A.R i (A.F (A.R i x))) = 0
      rw [A.rf,A.ff,A.r]
  pp := by
    intro i j x
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j; exact (A.uf j x).symm
    · rename_i i; exact A.uf i x
    rename_i i j; exact A.uu i j x
  qq := by
    intro i j x
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j; exact shift A j x
    · rename_i i; exact (shift A i x).symm
    rename_i i j
    change A.F (A.R i (A.F (A.R j x))) = A.F (A.R j (A.F (A.R i x)))
    rw [A.rf,A.rf,A.ff,A.ff,A.rr i j]
  pq := by
    intro i j x
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [if_pos rfl]
      change A.F (A.F (A.T x)) = A.F (A.T (A.F x)) + x
      rw [A.tf,map_add,A.ff,A.ff,add_assoc,PencilElimination.twice (k := k),add_zero]
    · rename_i j
      rw [if_neg (Fin.succ_ne_zero j).symm,add_zero]
      change A.F (A.F (A.R j x)) = A.F (A.R j (A.F x))
      rw [A.rf]
    · rename_i i
      rw [if_neg (Fin.succ_ne_zero i),add_zero]
      change A.U i (A.F (A.T x)) = A.F (A.T (A.U i x))
      rw [A.uf,A.ut]
    rename_i i j
    simp only [Fin.succ_inj]
    change A.U i (A.F (A.R j x)) = A.F (A.R j (A.U i x)) + if i = j then x else 0
    rw [A.uf,A.ur,map_add]
    split <;> simp only [A.ff,map_zero]

theorem irreducible [IsAlgClosed k] [FiniteDimensional k V] (d : finrank k V = 32)
    (S : Submodule k V) (f : ∀ x ∈ S, A.F x ∈ S) (t : ∀ x ∈ S, A.T x ∈ S)
    (u : ∀ i, ∀ x ∈ S, A.U i x ∈ S) (r : ∀ i, ∀ x ∈ S, A.R i x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  apply (pairs (family A)).irreducible d S
  · intro i x h
    cases i using Fin.cases with
    | zero => exact f _ h
    | succ j => exact u j _ h
  intro i x h
  cases i using Fin.cases with
  | zero => exact f _ (t _ h)
  | succ j => exact f _ (r j _ h)

theorem compare [IsAlgClosed k] [FiniteDimensional k V] [FiniteDimensional k W]
    (dv : finrank k V = 32) (dw : finrank k W = 32) :
    ∃ E : V ≃ₗ[k] W, (∀ x, E (A.F x) = B.F (E x)) ∧ (∀ x, E (A.T x) = B.T (E x)) ∧
      (∀ i x, E (A.U i x) = B.U i (E x)) ∧ ∀ i x, E (A.R i x) = B.R i (E x) := by
  obtain ⟨E,p,q⟩ := equivalent (family A) (family B) dv dw
  have f : ∀ x, E (A.F x) = B.F (E x) := p 0
  refine ⟨E,f,?_,fun i => p i.succ,?_⟩
  · intro x
    have e : E (A.F (A.T x)) = B.F (B.T (E x)) := q 0 x
    rw [f] at e
    simpa only [B.ff] using congrArg B.F e
  intro i x
  have e : E (A.F (A.R i x)) = B.F (B.R i (E x)) := q i.succ x
  rw [f] at e
  simpa only [B.ff] using congrArg B.F e

end LieCharTwo.SpinCore
