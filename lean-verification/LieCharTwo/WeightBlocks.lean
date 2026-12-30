import LieCharTwo.SpecialSizes

namespace LieCharTwo.WeightBlocks

open Module FanoDirections PencilSwitch SpecialSizes

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (s : DirectSum.IsInternal W) (G : Grading W)
  {P : I → Prop} {A : ∀ j, Submodule k (W j)} {j a : I} {x y : L}

open scoped Classical

noncomputable def block (A : ∀ j, Submodule k (W j)) (P : I → Prop) : Submodule k L :=
  piece (fun j => (A j).map (W j).subtype) P

omit [FiniteDimensional k L] in
theorem inside (h : P j) (v : W j) (hv : v ∈ A j) : (v : L) ∈ block A P :=
  (le_iSup (fun u : {u // P u} => (A u.val).map (W u.val).subtype) ⟨j,h⟩ : _ ≤ block A P) ⟨v,hv,rfl⟩

omit [FiniteDimensional k L] in
theorem all {Q : Submodule k L} (h : ∀ j, P j → ∀ v ∈ A j, (v : L) ∈ Q) : block A P ≤ Q := by
  apply iSup_le
  rintro j _ ⟨v,hv,rfl⟩
  exact h _ j.property v hv

omit [FiniteDimensional k L] in
theorem full (W : I → Submodule k L) (P : I → Prop) :
    block (fun j => (⊤ : Submodule k (W j))) P = piece W P := by
  simp [block,Submodule.map_top]

include s in
theorem dim (A : ∀ j, Submodule k (W j)) (P : I → Prop) [DecidablePred P] :
    finrank k (block A P) = ∑ j : {j // P j}, finrank k (A j.val) := by
  let B := fun j : {j // P j} => (A j.val).map (W j.val).subtype
  have ind : iSupIndep B := (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).1.comp
    (Subtype.val_injective : Function.Injective (Subtype.val : {j // P j} → I))).mono
      (by rintro j _ ⟨v,_,rfl⟩; exact v.property)
  have inj : Function.Injective (DirectSum.coeLinearMap B) := ind.dfinsupp_lsum_injective
  change finrank k ↥(⨆ j, B j) = _
  rw [← DirectSum.range_coeLinearMap,LinearMap.finrank_range_of_inj inj,Module.finrank_directSum]
  exact Finset.sum_congr rfl fun j _ => (Submodule.equivMapOfInjective (W j.val).subtype
    (W j.val).subtype_injective (A j.val)).finrank_eq.symm

noncomputable def proj (s : DirectSum.IsInternal W) (j : I) (x : L) : W j :=
  let := DirectSum.IsInternal.chooseDecomposition W s
  DirectSum.decompose W x j

omit [FiniteDimensional k L] in
theorem self (hx : x ∈ W j) : (proj s j x : L) = x := by
  let := DirectSum.IsInternal.chooseDecomposition W s
  exact DirectSum.decompose_of_mem_same W hx

omit [FiniteDimensional k L] in
theorem other (hx : x ∈ W a) (ne : a ≠ j) : (proj s j x : L) = 0 := by
  let := DirectSum.IsInternal.chooseDecomposition W s
  exact DirectSum.decompose_of_mem_ne W hx ne

omit [FiniteDimensional k L] in
theorem add : proj s j (x+y) = proj s j x + proj s j y := by
  let := DirectSum.IsInternal.chooseDecomposition W s
  dsimp only [proj]
  rw [DirectSum.decompose_add]
  rfl

omit [FiniteDimensional k L] in
theorem zero : proj s j 0 = 0 := by
  let := DirectSum.IsInternal.chooseDecomposition W s
  dsimp only [proj]
  rw [DirectSum.decompose_zero]
  rfl

omit [FiniteDimensional k L] in
theorem member (hx : x ∈ block A P) (j : I) : proj s j x ∈ A j ∧ (¬ P j → proj s j x = 0) := by
  refine Submodule.iSup_induction (fun r : {r // P r} => (A r.val).map (W r.val).subtype)
    (motive := fun z => proj s j z ∈ A j ∧ (¬ P j → proj s j z = 0)) hx ?_ ?_ ?_
  · rintro ⟨r,h⟩ _ ⟨z,hz,rfl⟩
    by_cases e : r = j
    · subst r
      have q : proj s j (z : L) = z := Subtype.ext (self s z.property)
      exact ⟨q.symm ▸ hz,fun a => (a h).elim⟩
    have q : proj s j (z : L) = 0 := Subtype.ext (other s z.property e)
    exact ⟨q.symm ▸ (A j).zero_mem,fun _ => q⟩
  · simp [zero]
  rintro u v ⟨a,b⟩ ⟨c,d⟩
  rw [add]
  exact ⟨(A j).add_mem a c,fun g => by rw [b g,d g,add_zero]⟩

omit [FiniteDimensional k L] in
include s in
theorem build (hx : x ∈ piece W P) (h : ∀ j, P j → proj s j x ∈ A j) : x ∈ block A P := by
  let := DirectSum.IsInternal.chooseDecomposition W s
  rw [← DirectSum.sum_support_decompose W x]
  apply Submodule.sum_mem
  intro j _
  by_cases a : P j
  · exact inside a _ (h j a)
  rw [← full] at hx
  change (proj s j x : L) ∈ _
  rw [(member s hx j).2 a,Submodule.coe_zero]
  exact Submodule.zero_mem _

omit [FiniteDimensional k L] in
include G in
theorem bracket (hy : y ∈ W a) (j : I) : (proj s (j+a) ⁅x,y⁆ : L) = ⁅(proj s j x : L),y⁆ := by
  have t : x ∈ ⨆ j, W j := by rw [((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).2]; trivial
  refine Submodule.iSup_induction W (motive := fun z => (proj s (j+a) ⁅z,y⁆ : L) = ⁅(proj s j z : L),y⁆) t ?_ ?_ ?_
  · intro l z hz
    have g := G.close _ _ _ hz _ hy
    by_cases e : l = j
    · subst l; rw [self s g,self s hz]
    rw [other s g (fun q => e (add_right_cancel q)),other s hz e,zero_lie]
  · simp [zero]
  intro u v hu hv
  rw [add_lie,add,add,Submodule.coe_add,Submodule.coe_add,add_lie,hu,hv]

end LieCharTwo.WeightBlocks
