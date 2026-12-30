import LieCharTwo.SpecialIdeal
import LieCharTwo.HomogeneousEngel

namespace LieCharTwo.SpecialNil

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilElimination SpecialTorus SpecialForms SpecialSizes SpecialIdeal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I}
  {N : ∀ j, End k (W j)} {d : I → I → k} {t : L} (p : Data G i N d t) (s : DirectSum.IsInternal W)

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem diagonal (j : I) (a : G.χ j t = 0) {x y : L} (hx : x ∈ part N t 0) (hy : y ∈ part N t j) :
    ⁅x,y⁆ = 0 := by
  rw [part,ite_eq_left rfl] at hx
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_lie,G.act _ p.torus.1 _ _ (SpecialIdeal.sub G p j hy),a,zero_smul,smul_zero]

include p in
theorem closed (a : G.χ j t = 0) (b : G.χ l t = 0) {x y : L} (hx : x ∈ part N t j) (hy : y ∈ part N t l) :
    ⁅x,y⁆ ∈ part N t (j+l) := by
  by_cases z : j = 0
  · subst j; rw [diagonal G p l b hx hy]; exact Submodule.zero_mem _
  by_cases w : l = 0
  · subst l; rw [← lie_skew,diagonal G p j a hy hx,neg_zero]; exact Submodule.zero_mem _
  have yh := SpecialIdeal.sub G p l hy
  rw [part,ite_eq_right z] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  by_cases e : j = l
  · subst l
    change ⁅(x : L),y⁆ ∈ _
    rw [show ⁅(x : L),y⁆ = _ from (row G p z a x hx).1 ⟨y,yh⟩,PencilSwitch.cancel,part,ite_eq_left rfl]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have jl : Pair j l := ⟨z,w,e⟩
  rw [part,ite_eq_right (plus jl).1]
  exact ⟨_,LinearMap.mem_ker.mpr (mixed G p jl a b x hx ⟨y,yh⟩),rfl⟩

def vectors := {x : ideal G p s | ∃ j, G.χ j t = 0 ∧ (x.val : L) ∈ part N t j}

theorem full : Submodule.span k (vectors G p s) = ⊤ := by
  let f := (central k t).toSubmodule.subtype.comp (ideal G p s).toSubmodule.subtype
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have le : SpecialIdeal.radical G N t ≤ (Submodule.span k (vectors G p s)).map f := by
    apply iSup_le
    intro j x hx
    have e : x ∈ SpecialIdeal.radical G N t := inside G j.property hx
    let y : ideal G p s := ⟨⟨x,contained G p e⟩,e⟩
    exact ⟨y,Submodule.subset_span (show y ∈ vectors G p s from ⟨j.val,j.property,hx⟩),rfl⟩
  apply top_le_iff.mp
  intro x _
  obtain ⟨y,hy,e⟩ := le (show f x ∈ SpecialIdeal.radical G N t from x.property)
  exact inj e ▸ hy

theorem nil : LieModule.IsNilpotent (ideal G p s) (ideal G p s) := by
  apply HomogeneousEngel.nil _ (full G p s)
  · rintro x ⟨j,a,hx⟩ z
    exact Subtype.ext (Subtype.ext (action G p a hx z.val.property))
  rintro x ⟨j,a,hx⟩ y ⟨l,b,hy⟩
  exact ⟨j+l,by rw [G.add _ p.torus.1,a,b,zero_add],closed G p a b hx hy⟩

end LieCharTwo.SpecialNil
