import LieCharTwo.SwitchStep
import LieCharTwo.SectionCommon
import LieCharTwo.DirectionPlane

namespace LieCharTwo.SwitchProjection

open Module LinearMap SectionWeights FullEight SectionProjection SwitchTriple FanoDirections
  SectionCut SwitchRank

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  [FiniteDimensional k L] {T : Frame k L n} (p : Data T) (U : I →+ Index n) (inj : Function.Injective U)

theorem extend : ∀ i : I, i ≠ 0 → ∃ j l : I, Free i j l := by
  unfold SwitchTriple.Free
  decide

include inj in
theorem lift {i j l : I} (a : Free i j l) : Free (U i) (U j) (U l) := by
  obtain ⟨x,y,z,ij,il,jl,f⟩ := a
  exact ⟨SectionImage.nz U inj x,SectionImage.nz U inj y,SectionImage.nz U inj z,inj.ne ij,
    inj.ne il,inj.ne jl,by rw [← map_add]; exact inj.ne f⟩

include inj in
theorem upper {i : I} (h : i ≠ 0) : finrank k ((J T (U i)).map (coords U p)) ≤ 2 := by
  obtain ⟨f,r⟩ := project U p
  obtain ⟨s,S,e,c,m,b⟩ := SectionSimple.section_frame U p inj f r
  letI : LieAlgebra.IsSimple k ((alg T U) ⧸ ideal U p) := s
  obtain ⟨q⟩ := FullEight.make S c m b
  rw [← projected U p f r S e h]
  have z := (bounds S q h).2
  rcases dichotomy q with a|a <;> omega

variable [IsAlgClosed k] [LieAlgebra.IsSimple k L] {m : ℕ}
  (u : Uniform T m) (r : 2 ≤ m)
  (d : ∀ a b c, Free a b c → Good p a b c)

include inj u r d in
theorem exact_rank {i : I} (ni : i ≠ 0) : finrank k ((J T (U i)).map (coords U p)) = 2 := by
  obtain ⟨j,l,t⟩ := extend i ni
  have g := lift U inj t
  obtain ⟨x,hx,a,b,c⟩ := SwitchTriple.witness p g (d _ _ _ g)
  have f : 2 ≤ finrank k (J T (U i)) := by rwa [u _ g.1]
  have e := (PlaneSum.hyperplane p g.1 g.2.1 g.2.2.2.1 f).2
  have v : x ∈ J T (U i) := by rw [e]; exact ⟨hx,a⟩
  obtain ⟨y,hy,nz⟩ := SectionWeights.cross p g.1 g.2.1 g.2.2.2.1
  have ne : coords U p x ≠ 0 := fun h => c (congrFun h l)
  have w := DirectionPlane.independent (LinearMap.proj j : (I → k) →ₗ[k] k)
    (y := coords U p y) ne b nz
  apply le_antisymm (upper p U inj ni)
  refine le_trans w.ge (Submodule.finrank_mono ?_)
  exact sup_le (SpanOne.le ⟨_,v,rfl⟩) (SpanOne.le ⟨_,hy,rfl⟩)

include inj u r d in
theorem large : SectionRows.Large U p :=
  ⟨_, BinaryDiagonal.nz 0, (exact_rank p U inj u r d (BinaryDiagonal.nz 0)).ge⟩

end LieCharTwo.SwitchProjection
