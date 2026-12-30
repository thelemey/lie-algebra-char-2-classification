import LieCharTwo.SpecialForms

namespace LieCharTwo.SpecialIdeal

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilElimination SpecialTorus SpecialForms SpecialSizes

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I}
  {N : ∀ j, End k (W j)} {d : I → I → k} {t : L} (p : Data G i N d t) (s : DirectSum.IsInternal W)

open scoped Classical

noncomputable def part (N : ∀ j, End k (W j)) (t : L) (j : I) :=
  if j = 0 then k ∙ t else (LinearMap.ker (N j)).map (W j).subtype

noncomputable def radical (N : ∀ j, End k (W j)) (t : L) := piece (part N t) (fun j => G.χ j t = 0)

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem sub (j : I) : part N t j ≤ W j := by
  by_cases a : j = 0
  · subst j; rw [part,ite_eq_left rfl]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr p.torus.1)
  rw [part,ite_eq_right a]
  rintro _ ⟨x,_,rfl⟩
  exact x.property

omit [CharP k 2] in
include p in
theorem part_dim (a : G.χ j t = 0) (nj : j ≠ 0) : finrank k (part N t j) = 6 := by
  have u := (N j).finrank_range_add_finrank_ker
  rw [(even G p nj a).2,G.dim j nj] at u
  rw [part,ite_eq_right nj,← (Submodule.equivMapOfInjective (W j).subtype (W j).subtype_injective (LinearMap.ker (N j))).finrank_eq]
  omega

include p s in
theorem dim : finrank k (radical G N t) = 19 := by
  let E := {j // G.χ j t = 0}
  let A := fun j : E => part N t j.val
  have ind : iSupIndep (part N t) := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).1.mono (sub G p)
  have inj : Function.Injective (DirectSum.coeLinearMap A) :=
    (ind.comp (f := fun j : E => j.val) Subtype.val_injective).dfinsupp_lsum_injective
  have nt : t ≠ 0 := by
    intro h
    have e := p.torus.2.1
    rw [h,map_zero] at e
    exact zero_ne_one e
  let z : E := ⟨0,SpecialSizes.zero G p.torus⟩
  have dz : finrank k (A z) = 1 := by
    change finrank k (part N t 0) = 1
    rw [part,ite_eq_left rfl,finrank_span_singleton nt]
  have num : Fintype.card E = 4 := (count G p.torus).1
  change finrank k ↥(⨆ j, A j) = _
  rw [← DirectSum.range_coeLinearMap,LinearMap.finrank_range_of_inj inj,Module.finrank_directSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z),dz,Finset.sum_congr rfl (g := fun _ => 6)
      (fun j hj => part_dim G p j.property (fun e => (Finset.mem_erase.mp hj).1 (Subtype.ext e))),
    Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,num]
  decide

omit [CharP k 2] [FiniteDimensional k L] in
theorem inside (a : G.χ j t = 0) : part N t j ≤ radical G N t :=
  le_iSup (fun u : {u // G.χ u t = 0} => part N t u.val) ⟨j,a⟩

omit [FiniteDimensional k L] in
include p in
theorem line_mem : t ∈ radical G N t := by
  apply inside G (SpecialSizes.zero G p.torus)
  rw [part,ite_eq_left rfl]
  exact Submodule.mem_span_singleton_self _

include p in
theorem homogeneous (a : G.χ j t = 0) (b : G.χ l t = 0) {x y : L} (hx : x ∈ part N t j) (hy : y ∈ W l) :
    ⁅x,y⁆ ∈ radical G N t := by
  by_cases z : j = 0
  · subst j
    rw [part,ite_eq_left rfl] at hx
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_lie,G.act _ p.torus.1 _ _ hy,b,zero_smul,smul_zero]
    exact Submodule.zero_mem _
  by_cases w : l = 0
  · subst l
    rw [← lie_skew,G.act _ hy _ _ (sub G p j hx)]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (inside G a hx))
  rw [part,ite_eq_right z] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  by_cases e : j = l
  · subst l
    change ⁅(x : L),y⁆ ∈ _
    rw [show ⁅(x : L),y⁆ = _ from (row G p z a x hx).1 ⟨y,hy⟩]
    exact Submodule.smul_mem _ _ (line_mem G p)
  have jl : Pair j l := ⟨z,w,e⟩
  apply inside G (j := j+l) (by rw [G.add _ p.torus.1,a,b,zero_add])
  rw [part,ite_eq_right (plus jl).1]
  exact ⟨_,LinearMap.mem_ker.mpr (mixed G p jl a b x hx ⟨y,hy⟩),rfl⟩

include p s in
theorem stable {x y : L} (hx : x ∈ radical G N t) (hy : y ∈ eig t (0 : k)) : ⁅x,y⁆ ∈ radical G N t := by
  rw [(identify G s p.torus).1] at hy
  refine Submodule.iSup_induction (fun j : {u // G.χ u t = 0} => part N t j.val)
    (motive := fun x => ⁅x,y⁆ ∈ radical G N t) hx ?_ ?_ ?_
  · intro j x hx
    refine Submodule.iSup_induction (fun l : {u // G.χ u t = 0} => W l.val)
      (motive := fun y => ⁅x,y⁆ ∈ radical G N t) hy (fun l y h => homogeneous G p j.property l.property hx h) ?_ ?_
    · rw [lie_zero]; exact Submodule.zero_mem _
    intro u v a b
    rw [lie_add]; exact Submodule.add_mem _ a b
  · rw [zero_lie]; exact Submodule.zero_mem _
  intro u v a b
  rw [add_lie]; exact Submodule.add_mem _ a b

def central (k : Type*) [Field k] [LieAlgebra k L] (t : L) : LieSubalgebra k L where
  toSubmodule := eig t (0 : k)
  lie_mem' := by
    intro x y hx hy
    apply SpecialSizes.mem.mpr
    rw [leibniz_lie,SpecialSizes.mem.mp hx,SpecialSizes.mem.mp hy,zero_smul,zero_smul,zero_lie,lie_zero,add_zero,zero_smul]

noncomputable def ideal (p : Data G i N d t) (s : DirectSum.IsInternal W) : LieIdeal k (central k t) where
  toSubmodule := (radical G N t).comap (central k t).toSubmodule.subtype
  lie_mem := by
    intro x y hy
    change ⁅(x : L),(y : L)⁆ ∈ radical G N t
    rw [← lie_skew]
    exact Submodule.neg_mem _ (stable G p s hy x.property)

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem contained : radical G N t ≤ (central k t).toSubmodule := by
  apply iSup_le
  intro j x hx
  apply SpecialSizes.mem.mpr
  rw [G.act _ p.torus.1 _ _ (sub G p j.val hx),j.property]

theorem ideal_dim : finrank k (ideal G p s) = 19 := by
  let C := (central k t).toSubmodule
  have le : radical G N t ≤ LinearMap.range C.subtype := by rw [Submodule.range_subtype]; exact contained G p
  change finrank k ((radical G N t).comap C.subtype) = 19
  rw [(Submodule.equivMapOfInjective C.subtype C.subtype_injective _).finrank_eq,
    Submodule.map_comap_eq_of_le le,dim G p s]

include p s in
theorem quotient_dim (h : finrank k (W 0) = 3) : finrank k ((central k t) ⧸ ideal G p s) = 8 := by
  have a := (ideal G p s).toSubmodule.finrank_quotient_add_finrank
  have b : finrank k (central k t) = 27 := (sizes G s h p.torus).2.1
  have c := ideal_dim G p s
  change finrank k ((central k t) ⧸ ideal G p s) + finrank k (ideal G p s) = finrank k (central k t) at a
  omega

include p in
theorem square (a : G.χ j t = 0) {x : L} (hx : x ∈ part N t j) : ∃ c : k, G.sqr x = c • t := by
  by_cases z : j = 0
  · subst j
    rw [part,ite_eq_left rfl] at hx
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨u^2,by rw [G.scale,p.torus.2.2.1]⟩
  rw [part,ite_eq_right z] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  exact ⟨_,(row G p z a x hx).2⟩

include p in
theorem action (a : G.χ j t = 0) {x y : L} (hx : x ∈ part N t j) (hy : y ∈ central k t) : ⁅x,⁅x,y⁆⁆ = 0 := by
  obtain ⟨c,e⟩ := square G p a hx
  have u : ⁅t,y⁆ = (0 : k) • y := SpecialSizes.mem.mp hy
  rw [← G.restricted,e,smul_lie,u,zero_smul,smul_zero]

include p s in
theorem restricted {x : L} (hx : x ∈ radical G N t) : G.sqr x ∈ radical G N t := by
  refine Submodule.iSup_induction (fun j : {u // G.χ u t = 0} => part N t j.val)
    (motive := fun x => x ∈ radical G N t ∧ G.sqr x ∈ radical G N t) hx ?_ ?_ ?_ |>.2
  · intro j y hy
    obtain ⟨u,e⟩ := square G p j.property hy
    exact ⟨inside G j.property hy,e.symm ▸ Submodule.smul_mem _ u (line_mem G p)⟩
  · have z := G.scale 0 (0 : L)
    simp at z
    simp [z]
  rintro u v ⟨a,b⟩ ⟨c,d⟩
  rw [G.pol]
  exact ⟨Submodule.add_mem _ a c,Submodule.add_mem _ (Submodule.add_mem _ b d) (stable G p s a (contained G p c))⟩

end LieCharTwo.SpecialIdeal
