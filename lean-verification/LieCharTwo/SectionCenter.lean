import LieCharTwo.SectionRows

namespace LieCharTwo.SectionCenter

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)

include inj in
theorem center : ideal U p = LieAlgebra.center k (alg T U) := by
  apply le_antisymm
  · intro x m
    apply (LieModule.mem_maxTrivSubmodule k (alg T U) (alg T U) x).mpr
    intro y
    apply Subtype.ext
    change ⁅(y : L),(x : L)⁆ = 0
    rw [← lie_skew,vanish U p (x := (x : L)) (y := (y : L)) m y.property,neg_zero]
  intro x m
  have t := (LieModule.mem_maxTrivSubmodule k (alg T U) (alg T U) x).mp m
  obtain ⟨g,r⟩ := project U p
  letI := (SectionSimple.quotient U p inj).1
  apply (r.kill _ x.property).mp
  apply simple_ad_injective (k := k)
  apply LieDerivation.ext
  intro y
  obtain ⟨v,hv,rfl⟩ := r.onto y
  have e : ⁅v,(x : L)⁆ = 0 := congrArg Subtype.val (t (⟨v,hv⟩ : alg T U))
  rw [map_zero,LieDerivation.zero_apply,ad_apply,← r.lie _ x.property _ hv,← lie_skew,e,neg_zero,map_zero]

include p inj in
theorem perfect :
    ⁅(⊤ : LieIdeal k (alg T U)),(⊤ : LieIdeal k (alg T U))⁆ = ⊤ := by
  let D := ⁅(⊤ : LieIdeal k (alg T U)),(⊤ : LieIdeal k (alg T U))⁆
  let V := D.toSubmodule.map (alg T U).toSubmodule.subtype
  have t (x y : L) (hx : x ∈ space T U) (hy : y ∈ space T U) : ⁅x,y⁆ ∈ V :=
    ⟨⁅(⟨x,hx⟩ : alg T U),(⟨y,hy⟩ : alg T U)⁆,
      (LieSubmodule.lie_le_iff _ _ _).mp le_rfl _ trivial _ trivial,rfl⟩
  have v (i : I) : J T (U i) ≤ V := by
    by_cases ni : i = 0
    · rw [ni,map_zero,SectionWeights.zero p]; exact bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨x,m,y,l,rfl⟩
    rw [← root T U ni] at m l
    exact t _ _ (part T U i m) (part T U i l)
  have w : space T U ≤ V := by
    apply iSup_le
    intro a
    by_cases z : a = 0
    · rw [z,origin]; exact iSup_le v
    obtain ⟨r,nr,ne⟩ := (show ∀ a : I, ∃ r : I, r ≠ 0 ∧ r ≠ a by decide) a
    obtain ⟨u,l,g⟩ := SectionWeights.cross p (SectionImage.nz U inj nr) (SectionImage.nz U inj z) (inj.ne ne)
    have m : u ∈ H T U := le_iSup (fun i => J T (U i)) r l
    intro y hy
    have e := V.smul_mem (p.χ (U a) u)⁻¹ (t u y (SectionImage.inside U m) (part T U a hy))
    rwa [p.act _ (tor T U m) _ _ (sector T U a hy),inv_smul_smul₀ g] at e
  apply top_unique
  intro x _
  obtain ⟨y,m,g⟩ := w x.property
  exact (show y = x from Subtype.ext g) ▸ m

variable [FiniteDimensional k L]

include h in
theorem count :
    finrank k ((H T U).map f) + finrank k (Z U p) = finrank k (H T U) := by
  let M := H T U
  let K := ker (f.comp M.subtype)
  have e : K.map M.subtype = Z U p := by
    ext x; constructor
    · rintro ⟨u,g,rfl⟩
      exact (h.kill _ (SectionImage.inside U u.property)).mp g
    intro m
    exact ⟨⟨x,m.1⟩,(h.kill _ (SectionImage.inside U m.1)).mpr m,rfl⟩
  have d := (K.equivMapOfInjective M.subtype M.subtype_injective).finrank_eq
  rw [e] at d
  rw [← d]; exact SectionProjection.image_rank _ _

include inj in
theorem projected (g : SectionRows.Large U p) :
    3 + finrank k (Z U p) = finrank k (H T U) := by
  obtain ⟨f,h⟩ := project U p
  obtain ⟨_,S,e,_,m,_⟩ := SectionSimple.section_frame U p inj f h
  have d := S.dim_full m
  rw [SectionRows.large U p inj f h g,SectionSelf.torus U f S e] at d
  have z := count U p f h
  omega

end LieCharTwo.SectionCenter
