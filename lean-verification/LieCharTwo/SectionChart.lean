import LieCharTwo.Note215
import LieCharTwo.SectionRadical
import LieCharTwo.FrameReduction

namespace LieCharTwo.SectionChart

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  PencilSwitch PencilNormal PencilGeneric PencilMaximum PencilLocal PencilTwist SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n}

structure Chart (p : Data T) (U : I →+ Index n) (Q : Type*) [LieRing Q] [LieAlgebra k Q]
    [FiniteDimensional k Q] where
  inj : Function.Injective U
  zero : Z U p = ⊥
  f : L →ₗ[k] Q
  image : Image U p f
  S : Frame k Q 3
  wt : ∀ a, S.X a = SectionImage.R T U f a
  G : Grading S.X
  regular : Regular G
  b : Base (table G regular)
  res : Note208.Result G regular b

theorem make [IsAlgClosed k] (p : Data T) (U : I →+ Index n)
    (inj : Function.Injective U) (r : Note215.Row p U 2) :
    Nonempty (Chart p U ((alg T U) ⧸ ideal U p)) := by
  obtain ⟨_,_,_,_,d,rank,c,_⟩ := r
  have z : Z U p = ⊥ := Submodule.finrank_eq_zero.mp (c le_rfl).2
  obtain ⟨f,h⟩ := project U p
  obtain ⟨s,S,e,t,m,w⟩ := SectionSimple.section_frame U p inj f h
  letI : LieAlgebra.IsSimple k ((alg T U) ⧸ ideal U p) := s
  have size := S.dim_full m
  have a : finrank k ((alg T U) ⧸ ideal U p) = 59 := d
  have b : finrank k S.H = 3 := by omega
  obtain ⟨G,v,y,_⟩ := FrameReduction.input S t b m w
  obtain ⟨u⟩ := exists_base (table G v)
  refine ⟨inj,z,f,h,S,e,G,v,u,SectionActive.all G v u y ?_⟩
  intro i ni
  rw [SectionProjection.projected U p f h S e ni]
  exact rank i ni

variable (d : Chart p U Q) {i j : I} {x y : L}

include d in
theorem eq (a : x ∈ space T U) (b : y ∈ space T U) (e : d.f x = d.f y) : x = y := by
  have t := (d.image.kill _ ((space T U).sub_mem a b)).mp (by rw [map_sub,e,sub_self])
  rw [d.zero,Submodule.mem_bot] at t
  exact sub_eq_zero.mp t

theorem root_map (ni : i ≠ 0) : d.S.X i = (T.X (U i)).map d.f := by
  rw [d.wt,SectionImage.R,root T U ni]

theorem inside (ni : i ≠ 0) : T.X (U i) ≤ space T U := by
  rw [← root T U ni]; exact part T U _

theorem on_root (ni : i ≠ 0) (m : x ∈ T.X (U i)) : d.f x ∈ d.S.X i := by
  rw [root_map d ni]; exact ⟨x,m,rfl⟩

theorem torus : d.S.H = (H T U).map d.f := SectionSelf.torus U d.f d.S d.wt

theorem value (m : x ∈ H T U) (ni : i ≠ 0) : d.G.χ i (d.f x) = p.χ (U i) x := by
  have a : d.f x ∈ d.S.X 0 := by
    change d.f x ∈ d.S.H; rw [torus d]; exact ⟨x,m,rfl⟩
  obtain ⟨y,l,nz⟩ := SectionImage.big U p d.inj d.f d.image i ni
  have t := d.G.act _ a i y (by rw [d.wt]; exact l)
  exact smul_left_injective k nz (t.symm.trans (SectionImage.act U p d.f d.image m i l))

theorem thin (ni : i ≠ 0) (m : x ∈ T.X (U i)) :
    Thin (T.X (U i)) x ↔ Thin (d.S.X i) (d.f x) := by
  have u := inside (T := T) (U := U) ni
  constructor
  · rintro ⟨v,g⟩
    refine ⟨d.f v,fun y l => ?_⟩
    rw [root_map d ni] at l
    obtain ⟨z,h,rfl⟩ := l
    obtain ⟨c,w⟩ := g _ h
    exact ⟨c,by rw [← d.image.lie _ (u m) _ (u h),w,map_smul]⟩
  rintro ⟨w,g⟩
  obtain ⟨v,r,rfl⟩ := d.image.onto w
  refine ⟨v,fun y l => ?_⟩
  obtain ⟨c,e⟩ := g _ (on_root d ni l)
  exact ⟨c,eq d ((alg T U).lie_mem (u m) (u l)) ((space T U).smul_mem _ r)
    (by rw [d.image.lie _ (u m) _ (u l),e,map_smul])⟩

end LieCharTwo.SectionChart
