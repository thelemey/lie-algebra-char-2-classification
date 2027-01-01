import LieCharTwo.AxisSections
import LieCharTwo.GlobalBracket

namespace LieCharTwo.GlobalCount

open Module AxisSections GlobalSection

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L} (p : Special T i r t)

open scoped Classical

include p in
theorem zero : r 0 = 0 := SwitchDiagonal.zero r p.add

include p in
theorem count :
    Fintype.card {j // r j = 0} = 2^(n-1) ∧ Fintype.card {j // r j ≠ 0} = 2^(n-1) := by
  let e : {j // r j = 0} ≃ {j // r j ≠ 0} :=
    { toFun := fun j => ⟨i+j.val,by rw [p.add,p.axis,j.property,add_zero]; exact one_ne_zero⟩
      invFun := fun j => ⟨i+j.val,by rw [p.add,p.axis,(AxisLabels.bit.mp (p.bit _)).resolve_left j.property,
        PencilElimination.twice (k := k)]⟩
      left_inv := fun j => Subtype.ext (SectionWeights.back i j.val)
      right_inv := fun j => Subtype.ext (SectionWeights.back i j.val) }
  have h := Fintype.card_congr e
  have m := Fintype.card_subtype_compl (fun j => r j = 0)
  have f : Fintype.card (Index n) = 2^n := by simp [Index,ZMod.card]
  have z : i ≠ 0 := fun u => zero_ne_one ((zero p).symm.trans (u ▸ p.axis))
  have a : 0 < n := by
    by_contra! l
    exact z (funext fun j => False.elim ((Nat.not_lt_of_ge (Nat.zero_le j.val)) (j.isLt.trans_le l)))
  have g : (2:ℕ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel a]
  rw [← h,f,g] at m
  rw [← h]
  omega

include p in
theorem sum (f : Index n → ℕ) {a b c : ℕ} (u : f 0 = a)
    (v : ∀ j, j ≠ 0 → r j = 0 → f j = b) (w : ∀ j, r j = 1 → f j = c) :
    ∑ j, f j = a + (2^(n-1)-1)*b + 2^(n-1)*c := by
  let z : {j // r j = 0} := ⟨0,zero p⟩
  have h₁ : ∑ j : {j // r j = 0}, f j = a + (2^(n-1)-1)*b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have g : f z = a := u
    have val (j : {x // r x = 0}) (m : j ∈ Finset.univ.erase z) : f j = b :=
      v j.val (fun e => (Finset.mem_erase.mp m).1 (Subtype.ext e)) j.property
    rw [g,Finset.sum_const_nat (m := b) val,
      Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,(count p).1]
  have h₂ : ∑ j : {j // r j ≠ 0}, f j = 2^(n-1)*c := by
    have val (j : {x // r x ≠ 0}) (_ : j ∈ Finset.univ) : f j = c :=
      w j.val ((AxisLabels.bit.mp (p.bit j.val)).resolve_left j.property)
    rw [Finset.sum_const_nat (m := c) val,
      Finset.card_univ,(count p).2]
  rw [← h₁,← h₂]
  let e := Equiv.sumCompl (fun j => r j = 0)
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl),Fintype.sum_sum_type] <;> rfl

theorem dimension (T : Frame k L n) (i : Index n) (r : Index n → k) (s : ℤ) :
    finrank k (GlobalBracket.F T i r s) = ∑ j, finrank k (GlobalStep.piece T i r s j) := by
  let A := GlobalStep.piece T i r s
  have ind : iSupIndep A :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top T.X).mp T.directSum).1.mono
      (GlobalStep.sub T i r s)
  have inj : Function.Injective (DirectSum.coeLinearMap A) := ind.dfinsupp_lsum_injective
  change finrank k ↥(⨆ j, A j) = _
  rw [← DirectSum.range_coeLinearMap,LinearMap.finrank_range_of_inj inj,Module.finrank_directSum]

end LieCharTwo.GlobalCount
