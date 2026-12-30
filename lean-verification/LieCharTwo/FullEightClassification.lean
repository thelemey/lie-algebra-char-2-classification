import LieCharTwo.FrameDimension
import LieCharTwo.Note205
import LieCharTwo.Note214

namespace LieCharTwo.FullEightClassification

open Module CubicCriterion

variable {k L R : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]

def Branch (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] : Prop :=
  LieAlgebra.IsSimple k L ∧ ∃ T : Frame k L 3, T.SelfCentralizing ∧ T.Full 8 ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b)

omit [IsAlgClosed k] in
theorem cases_of (b : Branch k L) :
    (finrank k L = 58 ∧ Note204.Branch k L) ∨ (finrank k L = 59 ∧ Note214.Branch k L) := by
  obtain ⟨s,T,e,m,r⟩ := b
  letI : LieAlgebra.IsSimple k L := s
  obtain ⟨p⟩ := FullEight.make T e m r
  rcases FullEight.dichotomy p with ⟨h,d⟩|⟨h,d⟩
  · exact Or.inl ⟨d,s,T,e,h,m,r⟩
  exact Or.inr ⟨d,s,T,e,h,m,r⟩

omit [IsAlgClosed k] in
theorem dimension (b : Branch k L) : finrank k (envelope k L) = 59 := by
  obtain ⟨s,T,e,m,_⟩ := b
  letI : LieAlgebra.IsSimple k L := s
  have t := FrameDimension.dimension T e
  have d := T.dim_full m
  omega

theorem classify (b : Branch k L) (c : Branch k R) :
    Nonempty (L ≃ₗ⁅k⁆ R) ↔ finrank k L = finrank k R := by
  constructor
  · rintro ⟨E⟩; exact E.toLinearEquiv.finrank_eq
  intro d
  rcases cases_of b with ⟨x,u⟩|⟨x,u⟩ <;> rcases cases_of c with ⟨y,v⟩|⟨y,v⟩
  · exact Note205.unique u v
  · omega
  · omega
  exact Note214.unique u v

omit [IsAlgClosed k] in
theorem rows (z : k) (hz : z^3 = z+1) :
    (letI := SpinLie58.ring z hz
     letI := SpinLie58.algebra z hz
     Branch k (SpinCut58.ideal z hz) ∧ finrank k (SpinCut58.ideal z hz) = 58) ∧
    (letI := ModelLie59.ring z hz
     letI := ModelLie59.algebra z hz
     Branch k (SparseEight.I → k) ∧ finrank k (SparseEight.I → k) = 59) := by
  constructor
  · letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    obtain ⟨d,_,s,T,e,_,m,r⟩ := Note204.model z hz
    exact ⟨⟨s,T,e,m,r⟩,d⟩
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  obtain ⟨d,s,_,T,e,_,m,r⟩ := Note212.model z hz
  exact ⟨⟨s,T,e,m,r⟩,d⟩

theorem note (b : Branch k L) :
    HasRank k L 3 ∧ finrank k (envelope k L) = 59 ∧
      ∃ (z : k) (hz : z^3 = z+1),
        (finrank k L = 58 ∧
          letI := SpinLie58.ring z hz
          letI := SpinLie58.algebra z hz
          Nonempty (L ≃ₗ⁅k⁆ SpinCut58.ideal z hz)) ∨
        (finrank k L = 59 ∧
          letI := ModelLie59.ring z hz
          letI := ModelLie59.algebra z hz
          Nonempty (L ≃ₗ⁅k⁆ (SparseEight.I → k))) := by
  obtain ⟨z,hz⟩ := CubicTorus.root k
  refine ⟨?_,dimension b,z,hz,?_⟩
  · obtain ⟨_,T,e,_⟩ := b
    exact GeneralRank.maximal e
  rcases cases_of b with ⟨d,u⟩|⟨d,u⟩
  · exact Or.inl ⟨d,Note205.classify u z hz⟩
  exact Or.inr ⟨d,Note214.classify u z hz⟩

end LieCharTwo.FullEightClassification
