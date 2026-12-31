import LieCharTwo.SectionSelf
import LieCharTwo.WeightIdeals

namespace LieCharTwo.SectionSimple

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)
  (S : Frame k Q 3) (e : ∀ a : I, S.X a = SectionImage.R T U f a)

open SectionImage

include h inj in
theorem perfect :
    ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆ = ⊤ := by
  let D := ⁅(⊤ : LieIdeal k Q),(⊤ : LieIdeal k Q)⁆
  have b (x y : Q) : ⁅x,y⁆ ∈ D := (LieSubmodule.lie_le_iff _ _ _).mp le_rfl x trivial y trivial
  have v (i : I) : J T (U i) ≤ D.toSubmodule.comap f := by
    by_cases ni : i = 0
    · rw [ni,map_zero,SectionWeights.zero p]; exact bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨x,m,y,l,rfl⟩
    rw [← root T U ni] at m l
    change f ⁅x,y⁆ ∈ D
    rw [h.lie _ (part T U i m) _ (part T U i l)]; exact b _ _
  apply top_unique
  intro x _
  refine BinaryDiagonal.extend _ (SectionImage.top U p f h) (P := fun y => y ∈ D)
    ?_ (D.zero_mem) (fun _ _ => D.add_mem) x
  intro a y m
  by_cases z : a = 0
  · subst a
    obtain ⟨u,t,rfl⟩ := m
    rw [origin] at t
    exact (show H T U ≤ D.toSubmodule.comap f from iSup_le v) t
  obtain ⟨r,nr,ne⟩ := (show ∀ a : I, ∃ r : I, r ≠ 0 ∧ r ≠ a by decide) a
  obtain ⟨u,l,g⟩ := SectionWeights.cross p (SectionImage.nz U inj nr) (SectionImage.nz U inj z) (inj.ne ne)
  have w : u ∈ H T U := le_iSup (fun i => J T (U i)) r l
  have t := D.smul_mem (p.χ (U a) u)⁻¹ (b (f u) y)
  rwa [act U p f h w _ m,inv_smul_smul₀ g] at t

include h inj e in
theorem simple : LieAlgebra.IsSimple k Q := by
  exact WeightIdeals.simple S (SectionSelf.self U p f h S e)
    (SectionSelf.full U p inj f h S e) (by decide)
    (SectionSelf.pairs U p inj f h S e) (SectionSelf.faithful U p inj f h S e)
    (perfect U p inj f h)

include h inj in
theorem section_frame : LieAlgebra.IsSimple k Q ∧ ∃ S : Frame k Q 3, (∀ a, S.X a = R T U f a) ∧
    S.SelfCentralizing ∧ S.Full 8 ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → CubicCriterion.RegularPair (S.X a) (S.X b) := by
  obtain ⟨S,r⟩ := frame U p inj f h
  exact ⟨simple U p inj f h S r,S,r,SectionSelf.self U p f h S r,
    SectionSelf.full U p inj f h S r,SectionSelf.pairs U p inj f h S r⟩

include inj in
theorem quotient :
    LieAlgebra.IsSimple k ((alg T U) ⧸ ideal U p) ∧
    ∃ S : Frame k ((alg T U) ⧸ ideal U p) 3, S.SelfCentralizing ∧ S.Full 8 ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → CubicCriterion.RegularPair (S.X a) (S.X b) := by
  obtain ⟨g,m⟩ := project U p
  obtain ⟨s,A,_,r,d,v⟩ := section_frame U p inj g m
  exact ⟨s,A,r,d,v⟩

end LieCharTwo.SectionSimple
