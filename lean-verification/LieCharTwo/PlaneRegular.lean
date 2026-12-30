import LieCharTwo.PlaneRows

namespace LieCharTwo.PlaneRegular

open Module FanoDirections PencilLabels PencilTwist PencilSwitch PencilTable SpecialSizes SpecialIdeal PlaneSection PlaneRows

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} {t : L}

variable (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3) (p : Axis G i j l t)

def point (k : Type*) [Field k] [LieAlgebra k L] (t : L) : central k t :=
  ⟨t,SpecialSizes.mem.mpr (by rw [lie_self,zero_smul])⟩

noncomputable def axis (k : Type*) [Field k] [LieAlgebra k L] (t : L) : LieIdeal k (central k t) where
  toSubmodule := k ∙ point k t
  lie_mem := by
    intro x y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have e : ⁅x,point k t⁆ = 0 := by
      apply Subtype.ext
      change ⁅(x : L),t⁆ = 0
      have q : ⁅t,(x : L)⁆ = (0 : k) • (x : L) := SpecialSizes.mem.mp x.property
      rw [← lie_skew,q,zero_smul,neg_zero]
    rw [lie_smul,e,smul_zero]
    exact Submodule.zero_mem _

omit [FiniteDimensional k L] [CharP k 2] in
include p in
theorem dim : finrank k (axis k t) = 1 := by
  have u : point k t ≠ 0 := by
    intro e
    have g : t = 0 := congrArg Subtype.val e
    have a := p.one
    rw [g,map_zero] at a
    exact zero_ne_one a
  exact finrank_span_singleton u

include s h p in
theorem quotient : finrank k ((central k t) ⧸ axis k t) = 26 := by
  have a := (axis k t).toSubmodule.finrank_quotient_add_finrank
  have b : finrank k (central k t) = 27 := (sizes_of_binary G s h (PlaneSection.binary G p)).2.1
  have c := dim G p
  change finrank k ((central k t) ⧸ axis k t) + finrank k (axis k t) = finrank k (central k t) at a
  omega

include s h p in
theorem plane (x : (form W G.χ j l).Nondegenerate) (y : (form W G.χ l j).Nondegenerate)
    (z : (form W G.χ (j+l) j).Nondegenerate) : Nonempty (PlaneModel.Plane k ((central k t) ⧸ axis k t)) := by
  obtain ⟨f,m,eq⟩ := PlaneQuotient.project (axis k t) (fun _ => Submodule.mem_span_singleton_self (point k t))
  let := DirectSum.IsInternal.chooseDecomposition W s
  have all (r u : I) (nr : r ≠ 0) (a : G.χ r t = 0) (n : (form W G.χ r u).Nondegenerate) : Row G f r u := by
    have e (x : W r) : f x = 0 ↔ x = 0 := by
      constructor
      · intro hx
        obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp ((eq _ (PlaneRows.weight G p.tor a x.property)).mp hx)
        have q : b • t = (x : L) := congrArg Subtype.val hb
        have g : (x : L) ∈ W 0 := q ▸ (W 0).smul_mem _ p.tor
        have a := DirectSum.decompose_of_mem_ne W g nr.symm
        rw [DirectSum.decompose_of_mem_same W x.property] at a
        exact Subtype.ext a
      rintro rfl
      exact map_zero f
    have : Nontrivial (W r) := Module.nontrivial_of_finrank_pos (R := k) (by rw [G.dim _ nr]; decide)
    obtain ⟨v,hv⟩ := exists_ne (0 : W r)
    refine ⟨⟨v,fun q => hv ((e v).mp q)⟩,?_⟩
    intro w
    rw [e,LinearMap.mem_ker]
    exact ⟨fun q => q.symm ▸ map_zero _,fun q => n.1 w (fun z => DFunLike.congr_fun q z)⟩
  have jl : Pair j l := ⟨p.free.2.1,p.free.2.2.1,p.free.2.2.2.2.1⟩
  exact PlaneRows.plane G f s h p m (all _ _ jl.1 p.a x) (all _ _ jl.2.1 p.b y)
    (all _ _ (plus jl).1 (by rw [G.add _ p.tor,p.a,p.b,zero_add]) z)

include p in
theorem toroidal : G.sqr t = t := by
  apply CentralLocal.sep G p.free (G.tor _ _ p.tor) p.tor
  · rw [tor_square G p.tor p.free.1,p.one,one_pow]
  · rw [tor_square G p.tor p.free.2.1,p.a,zero_pow (by decide : 2 ≠ 0)]
  · rw [tor_square G p.tor p.free.2.2.1,p.b,zero_pow (by decide : 2 ≠ 0)]

variable {N : ∀ j, End k (W j)} {d : I → I → k} (a : SpecialForms.Data G i N d t)

include a s h in
theorem outside (jl : Pair j l) (ne : ¬ (G.χ j t = 0 ∧ G.χ l t = 0)) :
    ∃ (r : I) (v : L), Axis G r j l v ∧ G.sqr v = v ∧ finrank k ((central k v) ⧸ axis k v) = 26 ∧
      Nonempty (PlaneModel.Plane k ((central k v) ⧸ axis k v)) := by
  obtain ⟨r,g⟩ := PencilPropagation.basis _ _ jl
  have q := (PencilPropagation.permute _ _ _ (PencilPropagation.permute _ _ _ g).1).2.1
  obtain ⟨v,hv,A,B,C⟩ := coords G h q 1 0 0
  have u : Axis G r j l v := ⟨q,hv,A,B,C⟩
  refine ⟨r,v,u,toroidal G u,quotient G s h u,plane G s h u (SpecialForms.regular G a jl ne)
    (SpecialForms.regular G a (PencilTwist.flip jl) (fun e => ne ⟨e.2,e.1⟩)) (SpecialForms.regular G a (plus jl) ?_)⟩
  rintro ⟨e,f⟩
  rw [G.add _ a.torus.1,f,zero_add] at e
  exact ne ⟨f,e⟩

end LieCharTwo.PlaneRegular
