import Mathlib

namespace LieCharTwo.CentralLine

open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A common eigenspace of the first half of a system of Weyl pairs. -/
theorem bound {n : ℕ} (E F : Fin n → End k V)
    (comm : ∀ i j x, E i (E j x) = E j (E i x))
    (pair : ∀ i j x, E i (F j x) = F j (E i x) + if i = j then x else 0)
    (S : Submodule k V) (kill : ∀ i, ∀ x ∈ S, E i x = 0) :
    2^n * finrank k S ≤ finrank k V := by
  induction n generalizing V with
  | zero => simpa using S.finrank_le
  | succ n ih =>
    let A := E 0
    let B := F 0
    let U := ker A
    have big : 2 * finrank k U ≤ finrank k V := by
      have inc : U ≤ range A := by
        intro x hx
        have e : E 0 x = 0 := hx
        exact ⟨B x,by change E 0 (F 0 x) = x; rw [pair,e,map_zero,zero_add,ite_eq_left rfl]⟩
      have a := Submodule.finrank_mono inc
      have b := A.finrank_range_add_finrank_ker
      unfold U at *
      omega
    have ee (i : Fin n) : ∀ x ∈ U, E i.succ x ∈ U := by
      intro x hx
      change E 0 (E i.succ x) = 0
      rw [comm,show E 0 x = 0 from hx,map_zero]
    have ff (i : Fin n) : ∀ x ∈ U, F i.succ x ∈ U := by
      intro x hx
      change E 0 (F i.succ x) = 0
      rw [pair,show E 0 x = 0 from hx,map_zero,ite_eq_right (Fin.succ_ne_zero i).symm,add_zero]
    let e : Fin n → End k U := fun i => (E i.succ).restrict (ee i)
    let f : Fin n → End k U := fun i => (F i.succ).restrict (ff i)
    have a (i j) (x : U) : e i (e j x) = e j (e i x) := Subtype.ext (comm _ _ _)
    have b (i j) (x : U) : e i (f j x) = f j (e i x) + if i = j then x else 0 := by
      apply Subtype.ext
      have t := pair i.succ j.succ x.val
      simp only [Fin.succ_inj] at t
      split_ifs at t ⊢ <;> exact t
    let T := S.comap U.subtype
    have le : S ≤ U := fun x hx => kill 0 x hx
    have dim : finrank k S ≤ finrank k T := by
      let g : S →ₗ[k] T := (Submodule.inclusion le).codRestrict T (fun x => x.property)
      exact finrank_le_finrank_of_injective (f := g) (fun _ _ h => Subtype.ext (congrArg (fun x : T => x.val.val) h))
    have t := ih e f a b T (fun i x hx => Subtype.ext (kill i.succ _ hx))
    rw [pow_succ',mul_assoc]
    exact le_trans (Nat.mul_le_mul_left 2 (le_trans (Nat.mul_le_mul_left _ dim) t)) big


variable [IsAlgClosed k]

theorem common [Nontrivial V] {n : ℕ} (E : Fin n → End k V)
    (comm : ∀ i j x, E i (E j x) = E j (E i x)) :
    ∃ (y : V) (a : Fin n → k), y ≠ 0 ∧ ∀ i, E i y = a i • y := by
  induction n generalizing V with
  | zero =>
    obtain ⟨y,hy⟩ := exists_ne (0 : V)
    exact ⟨y,0,hy,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := (E 0).exists_eigenvalue
    let U := (E 0).eigenspace c
    let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hc)
    have ee (i : Fin n) : ∀ x ∈ U, E i.succ x ∈ U := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [comm,hx,map_smul]
    let e : Fin n → End k U := fun i => (E i.succ).restrict (ee i)
    obtain ⟨y,a,hy,ha⟩ := ih e (fun _ _ _ => Subtype.ext (comm _ _ _))
    refine ⟨y.val,Fin.cons c a,fun h => hy (Subtype.ext h),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Module.End.mem_eigenspace_iff.mp y.property
    | succ i => exact congrArg U.subtype (ha i)

theorem line {n : ℕ} (dim : finrank k V = 2^n) (E F : Fin n → End k V)
    (comm : ∀ i j x, E i (E j x) = E j (E i x))
    (pair : ∀ i j x, E i (F j x) = F j (E i x) + if i = j then x else 0) :
    ∃ (y : V) (a : Fin n → k), y ≠ 0 ∧ (∀ i, E i y = a i • y) ∧
      ∀ z, (∀ i, E i z = a i • z) → ∃ c : k, z = c • y := by
  let : Nontrivial V := finrank_pos_iff.mp (by rw [dim]; positivity : 0 < finrank k V)
  obtain ⟨y,a,hy,ha⟩ := common E comm
  let G : Fin n → End k V := fun i => E i - a i • LinearMap.id
  have g i x : G i x = E i x - a i • x := rfl
  have t i j x : G i (G j x) = G j (G i x) := by
    simp only [g,map_sub,map_smul,comm i j]
    module
  have u i j x : G i (F j x) = F j (G i x) + if i = j then x else 0 := by
    rw [g,g,map_sub,map_smul,pair]
    abel
  let S := ⨅ i, ker (G i)
  have mem x : x ∈ S ↔ ∀ i, E i x = a i • x := by simp only [S,Submodule.mem_iInf,mem_ker,g,sub_eq_zero]
  have b := bound G F t u S (fun i x hx => mem_ker.mp ((iInf_le (fun j => ker (G j)) i : S ≤ ker (G i)) hx))
  rw [dim] at b
  have m : k ∙ y ≤ S := by
    rw [Submodule.span_le,Set.singleton_subset_iff]
    exact (mem y).mpr ha
  have eq : k ∙ y = S := by
    apply Submodule.eq_of_le_of_finrank_le m
    rw [finrank_span_singleton hy]
    exact Nat.le_of_mul_le_mul_left (by simpa using b : 2^n * finrank k S ≤ 2^n * 1) (by positivity)
  refine ⟨y,a,hy,ha,fun z hz => ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show z ∈ k ∙ y by rw [eq,mem]; exact hz)
  exact ⟨c,hc.symm⟩

end LieCharTwo.CentralLine
