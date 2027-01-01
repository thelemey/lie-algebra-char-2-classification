import LieCharTwo.SectionCentral
import LieCharTwo.SectionImage

namespace LieCharTwo.SectionSelf

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)
  (S : Frame k Q 3) (e : ∀ a : I, S.X a = SectionImage.R T U f a)

open SectionImage SectionCentral

include e in
theorem torus : S.H = (H T U).map f := by rw [Frame.H,e,R,origin]

include h e in
theorem self : S.SelfCentralizing := by
  apply criterion
  · intro a x m
    rw [e] at m
    obtain ⟨v,hv,rfl⟩ := m
    obtain ⟨c,l,d⟩ := diagonalize T _ (p.self _ (Frame.square_central (sector T U a hv)))
    refine acts S _ (fun b => c (U b)) (fun b r => by simp only [map_add,l]) ?_
    intro b y n
    rw [e] at n
    obtain ⟨w,hw,rfl⟩ := n
    have r := d _ w (sector T U b hw)
    rw [square_apply,ad_apply,ad_apply] at r
    rw [square_apply,ad_apply,ad_apply,← h.lie _ (part T U a hv) _ (part T U b hw),
      ← h.lie _ (part T U a hv) _ (part T U _ (supported T U a b hv hw)),r,map_smul]
  intro x m
  rw [torus U f S e] at m
  obtain ⟨v,hv,rfl⟩ := m
  refine acts S _ (fun b => p.χ (U b) v) (fun b r => by simp only [map_add,p.sum]) ?_
  intro b y n
  rw [e] at n
  rw [ad_apply,act U p f h hv b n]

include h e inj in
theorem faithful : Function.Injective (ad k Q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x r
  have t := central_weight S r
  rw [torus U f S e] at t
  obtain ⟨v,m,rfl⟩ := t
  apply (h.kill _ (inside U m)).mpr
  refine ⟨m,?_⟩
  change v ∈ ⨅ a, LinearMap.ker (p.χ (U a))
  rw [Submodule.mem_iInf]
  intro a
  change p.χ (U a) v = 0
  by_cases z : a = 0
  · subst a
    rw [map_zero]
    have b := p.sum 0 0 v
    rw [zero_add] at b
    exact (add_left_cancel ((add_zero (p.χ 0 v)).trans b)).symm
  obtain ⟨y,l,n⟩ := big U p inj f h a z
  have q := act U p f h m a l
  rw [← ad_apply (k := k),r,LieDerivation.zero_apply] at q
  exact (smul_eq_zero.mp q.symm).resolve_right n

include h e inj in
theorem full : S.Full 8 := by
  refine ⟨by decide,fun a na => ?_⟩
  rw [Frame.mult,e]; exact size U p inj f h a na

include h e inj in
theorem pairs (a b : I) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    CubicCriterion.RegularPair (S.X a) (S.X b) := by
  rw [e,e]
  intro x m nx
  obtain ⟨v,l,rfl⟩ := m
  have nzv : v ≠ 0 := fun u => nx (by rw [u,map_zero])
  obtain ⟨w,hw,c,nc,g⟩ := p.pairs _ _ (SectionImage.nz U inj na) (SectionImage.nz U inj nb)
    (inj.ne ne) _ (sector T U a l) nzv
  rw [← root T U na] at hw
  refine ⟨_,⟨w,hw,rfl⟩,c,nc,?_⟩
  rintro _ ⟨y,t,rfl⟩
  rw [← h.lie _ (part T U _ l) _ (part T U _ hw),
    ← h.lie _ (part T U _ (supported T U a a l hw)) _ (part T U _ t),
    g _ (sector T U b t),map_smul]

end LieCharTwo.SectionSelf
