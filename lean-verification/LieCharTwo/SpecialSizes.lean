import LieCharTwo.SpecialTorus

namespace LieCharTwo.SpecialSizes

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilPropagation PencilElimination SpecialTorus

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i : I} {N : ∀ j, End k (W j)} {t : L}
  (s : DirectSum.IsInternal W) (dim : finrank k (W 0) = 3) (ht : Torus G i N t)

open scoped Classical

omit [FiniteDimensional k L] in
include ht in
theorem zero : G.χ 0 t = 0 := by
  have a := G.add _ ht.1 0 0
  rwa [zero_add,twice (k := k)] at a

omit [FiniteDimensional k L] in
include ht in
theorem values (j : I) : G.χ j t = 0 ∨ G.χ j t = 1 := by
  by_cases a : j = 0
  · subst j; exact .inl (zero G ht)
  by_cases b : i = j
  · subst j; exact .inr ht.2.1
  have hi : i ≠ 0 := by rintro rfl; exact zero_ne_one ((zero G ht).symm.trans ht.2.1)
  exact (ht.2.2.2 j ⟨hi,a,b⟩).imp And.left And.left

omit [FiniteDimensional k L] in
include ht in
theorem count : Fintype.card {j // G.χ j t = 0} = 4 ∧ Fintype.card {j // G.χ j t ≠ 0} = 4 := by
  let e : {j // G.χ j t = 0} ≃ {j // G.χ j t ≠ 0} :=
    { toFun := fun j => ⟨i+j.val,by rw [G.add _ ht.1,ht.2.1,j.property,add_zero]; exact one_ne_zero⟩
      invFun := fun j => ⟨i+j.val,by rw [G.add _ ht.1,ht.2.1,(values G ht j).resolve_left j.property,twice (k := k)]⟩
      left_inv := fun j => Subtype.ext (by change i+(i+j.val) = j.val; rw [← add_assoc,PencilSwitch.cancel,zero_add])
      right_inv := fun j => Subtype.ext (by change i+(i+j.val) = j.val; rw [← add_assoc,PencilSwitch.cancel,zero_add]) }
  have h := Fintype.card_congr e
  have m := Fintype.card_subtype_compl (fun j => G.χ j t = 0)
  have n : Fintype.card I = 8 := by decide
  rw [n,← h] at m
  rw [← h]
  omega

noncomputable def piece (W : I → Submodule k L) (P : I → Prop) := ⨆ j : {j // P j}, W j.val

omit [CharP k 2] in
include s in
theorem size (P : I → Prop) [DecidablePred P] : finrank k (piece W P) = ∑ j : {j // P j}, finrank k (W j.val) := by
  let A := fun j : {j // P j} => W j.val
  have ind : iSupIndep A := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).1.comp
    (Subtype.val_injective : Function.Injective (Subtype.val : {j // P j} → I))
  have inj : Function.Injective (DirectSum.coeLinearMap A) := ind.dfinsupp_lsum_injective
  change finrank k ↥(⨆ j, A j) = _
  rw [← DirectSum.range_coeLinearMap,LinearMap.finrank_range_of_inj inj,Module.finrank_directSum]

include ht s dim in
theorem dimensions : finrank k (piece W (fun j => G.χ j t = 0)) = 27 ∧
    finrank k (piece W (fun j => G.χ j t ≠ 0)) = 32 := by
  obtain ⟨a,b⟩ := count G ht
  rw [size s,size s]
  constructor
  · let z : {j // G.χ j t = 0} := ⟨0,zero G ht⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have e : finrank k (W z.val) = 3 := dim
    rw [e,Finset.sum_congr rfl (g := fun _ => 8) (fun j hj => G.dim j.val (fun q =>
      (Finset.mem_erase.mp hj).1 (Subtype.ext q))),Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ,a]
    decide
  rw [Finset.sum_congr rfl (g := fun _ => 8) (fun j _ => G.dim j.val (fun q => j.property (q.symm ▸ zero G ht))),
    Finset.sum_const,Finset.card_univ,b]
  decide

def eig (t : L) (a : k) := LinearMap.ker (LieAlgebra.ad k L t - a • LinearMap.id)

omit [FiniteDimensional k L] [CharP k 2] in
theorem mem {x : L} {a : k} : x ∈ eig t a ↔ ⁅t,x⁆ = a • x := by
  change ⁅t,x⁆ - a • x = 0 ↔ _
  exact sub_eq_zero

omit [FiniteDimensional k L] [CharP k 2] in
theorem disjoint (t : L) : Disjoint (eig t (0 : k)) (eig t (1 : k)) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  simpa only [one_smul,zero_smul] using (mem.mp hy).symm.trans (mem.mp hx)

include ht s in
theorem identify : eig t (0 : k) = piece W (fun j => G.χ j t = 0) ∧
    eig t (1 : k) = piece W (fun j => G.χ j t ≠ 0) ∧ IsCompl (eig t (0 : k)) (eig t (1 : k)) := by
  let E := piece W (fun j => G.χ j t = 0)
  let O := piece W (fun j => G.χ j t ≠ 0)
  have he : E ≤ eig t (0 : k) := by
    apply iSup_le
    exact fun j x hx => mem.mpr (by rw [G.act _ ht.1 _ _ hx,j.property])
  have ho : O ≤ eig t (1 : k) := by
    apply iSup_le
    exact fun j x hx => mem.mpr (by rw [G.act _ ht.1 _ _ hx,(values G ht j).resolve_left j.property])
  have sup : E ⊔ O = ⊤ := by
    apply top_le_iff.mp
    rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).2]
    apply iSup_le
    intro j
    by_cases h : G.χ j t = 0
    · exact le_sup_of_le_left (le_iSup (fun x : {u // G.χ u t = 0} => W x.val) ⟨j,h⟩)
    exact le_sup_of_le_right (le_iSup (fun x : {u // G.χ u t ≠ 0} => W x.val) ⟨j,h⟩)
  have dis := disjoint (k := k) t
  have co : IsCompl (eig t (0 : k)) (eig t (1 : k)) := ⟨dis,codisjoint_iff.mpr
    (top_le_iff.mp (sup ▸ sup_le_sup he ho))⟩
  have a : IsCompl E O := ⟨dis.mono he ho,codisjoint_iff.mpr sup⟩
  have q := Submodule.finrank_add_eq_of_isCompl a
  have r := Submodule.finrank_add_eq_of_isCompl co
  have u := Submodule.finrank_mono he
  have v := Submodule.finrank_mono ho
  exact ⟨(Submodule.eq_of_le_of_finrank_le he (by omega)).symm,
    (Submodule.eq_of_le_of_finrank_le ho (by omega)).symm,co⟩

include ht s dim in
theorem sizes : IsCompl (eig t (0 : k)) (eig t (1 : k)) ∧
    finrank k (eig t (0 : k)) = 27 ∧ finrank k (eig t (1 : k)) = 32 := by
  obtain ⟨a,b,c⟩ := identify G s ht
  refine ⟨c,?_⟩
  rw [a,b]
  exact dimensions G s dim ht

end LieCharTwo.SpecialSizes
