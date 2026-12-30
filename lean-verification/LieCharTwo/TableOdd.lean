import LieCharTwo.TableMatch

namespace LieCharTwo.TableOdd

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable SymplecticSix

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  (P : MarkedTable k L)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {a : I} (ha : P.G.χ a P.t = 1)

include ha in
theorem chart : ∃ U : (P.E × P.E) ≃ₗ[k] P.W a, ∀ x : P.E × P.E,
    (U x : L) = P.V a x.1 + P.Z a x.2 := by
  let R : P.E × P.E →ₗ[k] L := (P.V a).comp (LinearMap.fst k _ _) + (P.Z a).comp (LinearMap.snd k _ _)
  let F := R.codRestrict (P.W a) (fun x => (P.W a).add_mem (vwt P.G P.p P.q ha x.1) (wt P.G P.p P.q ha x.2))
  have g : Function.Surjective F := by
    intro x
    obtain ⟨u,h,_⟩ := OddShifts.coordinates P.G P.p P.h P.q ha x.property
    have d : (x : L) - P.V a u ∈ range (P.Z a) := by
      rw [OddAtlas.onto P.G P.p P.q ha]
      exact ⟨h,(P.W a).sub_mem x.property (vwt P.G P.p P.q ha u)⟩
    obtain ⟨v,e⟩ := d
    refine ⟨(u,v),Subtype.ext ?_⟩
    change P.V a u + P.Z a v = (x : L)
    rw [e]; abel
  have n : a ≠ 0 := by
    intro h
    rw [h,SpecialSizes.zero P.G P.p.data.torus] at ha
    exact zero_ne_one ha
  have dim : finrank k (P.E × P.E) = finrank k (P.W a) := by
    have dimE : finrank k P.E = 4 := P.p.rank
    rw [Module.finrank_prod,dimE,P.G.dim _ n]
  exact ⟨LinearEquiv.ofBijective F ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr g,g⟩,
    fun _ => rfl⟩

variable {R : Type*} [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]

omit [CharP k 2] in
theorem extend {W : Submodule k L} {V : Submodule k R} (e : W ≃ₗ[k] V) :
    ∃ f : L →ₗ[k] R, ∀ x : W, f x = (e x : R) := by
  obtain ⟨g,t⟩ := W.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr W.subtype_injective)
  refine ⟨V.subtype.comp (e.toLinearMap.comp g),fun x => ?_⟩
  have h : g (x : L) = x := LinearMap.congr_fun t x
  rw [comp_apply,comp_apply,h] <;> rfl

omit [CharP k 2] in
theorem maps {W : Submodule k L} {V : Submodule k R} (e : W ≃ₗ[k] V)
    {F : L →ₗ[k] R} (t : ∀ x : W, F x = (e x : R)) : W.map F = V := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [show F x = _ from t ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).property
  intro y hy
  obtain ⟨x,r⟩ := e.surjective ⟨y,hy⟩
  exact ⟨x,x.property,(t x).trans (congrArg Subtype.val r)⟩

variable {P} {Q : MarkedTable k R} (d : TableMatch.Data P Q)

noncomputable def pair : P.E × P.E →ₗ[k] Q.E × Q.E :=
  (d.c⁻¹ • d.g.toLinearMap).prodMap (d.c • d.g.toLinearMap)

theorem bijective : Function.Bijective (pair d) := by
  constructor
  · intro x y g
    apply Prod.ext
    · have e : d.c⁻¹ • d.g x.1 = d.c⁻¹ • d.g y.1 := congrArg Prod.fst g
      apply d.g.injective
      simpa only [smul_inv_smul₀ d.nc] using congrArg (fun z : Q.E => d.c • z) e
    have e : d.c • d.g x.2 = d.c • d.g y.2 := congrArg Prod.snd g
    apply d.g.injective
    simpa only [inv_smul_smul₀ d.nc] using congrArg (fun z : Q.E => d.c⁻¹ • z) e
  intro y
  refine ⟨(d.g.symm (d.c • y.1),d.g.symm (d.c⁻¹ • y.2)),Prod.ext ?_ ?_⟩
  · change d.c⁻¹ • d.g (d.g.symm (d.c • y.1)) = y.1
    rw [d.g.apply_symm_apply,inv_smul_smul₀ d.nc]
  change d.c • d.g (d.g.symm (d.c⁻¹ • y.2)) = y.2
  rw [d.g.apply_symm_apply,smul_inv_smul₀ d.nc]

include ha in
theorem block : ∃ F : L →ₗ[k] R, (P.W a).map F = Q.W (d.σ a) ∧
    (∀ x, F (P.V a x) = d.c⁻¹ • Q.V (d.σ a) (d.g x)) ∧
    (∀ x, F (P.Z a x) = d.c • Q.Z (d.σ a) (d.g x)) := by
  obtain ⟨u,h⟩ := chart P ha
  obtain ⟨v,g⟩ := chart Q (d.odd ha)
  let e := (u.symm.trans (LinearEquiv.ofBijective (pair d) (bijective d))).trans v
  obtain ⟨F,t⟩ := extend e
  have val (x : P.E × P.E) :
      F (P.V a x.1 + P.Z a x.2) = Q.V (d.σ a) (d.c⁻¹ • d.g x.1) + Q.Z (d.σ a) (d.c • d.g x.2) := by
    rw [← h,t]
    change (v (pair d (u.symm (u x))) : R) = _
    rw [u.symm_apply_apply,g] <;> rfl
  refine ⟨F,?_,fun x => ?_,fun x => ?_⟩
  · exact maps e t
  · simpa only [map_zero,add_zero,smul_zero,map_smul] using val (x,0)
  simpa only [map_zero,zero_add,smul_zero,map_smul] using val (0,x)

end LieCharTwo.TableOdd
