import LieCharTwo.ModelChart59
import LieCharTwo.TorusFrame
import LieCharTwo.WeightIdeals

namespace LieCharTwo.Note212

open Module SparseEight SparsePairs TorusFrame CubicCriterion

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

/-- This conclusion also holds over the finite field of definition. -/
def Model (K M : Type*) [Field K] [CharP K 2] [LieRing M] [LieAlgebra K M] : Prop :=
  finrank K M = 59 ∧ LieAlgebra.IsSimple K M ∧
  (envelope K M).toSubmodule = LinearMap.range (ad K M) ∧
  ∃ S : Frame K M 3, S.SelfCentralizing ∧ finrank K S.H = 3 ∧ S.Full 8 ∧
    ∀ a d, a ≠ 0 → d ≠ 0 → a ≠ d → RegularPair (S.X a) (S.X d)

theorem pairs (b : Basis Idx k L) (h : TorusChart.Chart b) :
    ∀ a d, a ≠ 0 → d ≠ 0 → a ≠ d → RegularPair ((frame b (ofChart b h)).X a) ((frame b (ofChart b h)).X d) := by
  intro a d ha hd ne
  obtain ⟨i,rfl⟩ := (labels a).resolve_left ha
  obtain ⟨j,rfl⟩ := (labels d).resolve_left hd
  rw [TorusFrame.X,TorusFrame.X]
  exact TorusChart.regular b h i j (fun e => ne (congrArg label e))

theorem criterion [FiniteDimensional k L] (b : Basis Idx k L) (h : TorusChart.Chart b)
    (inner : (envelope k L).toSubmodule = LinearMap.range (ad k L)) : Model k L := by
  have faith := faithful b (ofChart b h)
  have self := CubicCriterion.central (frame b (ofChart b h)) faith inner (dim b (ofChart b h))
  have simple := WeightIdeals.simple (frame b (ofChart b h)) self (full b (ofChart b h)) (by decide)
    (pairs b h) faith (TorusChart.perfect b h)
  refine ⟨?_,simple,inner,frame b (ofChart b h),self,dim b (ofChart b h),full b (ofChart b h),pairs b h⟩
  rw [b.equivFun.finrank_eq,Module.finrank_pi,Fintype.card_congr SparsePairs.order]
  exact Fintype.card_fin 59

theorem rank [Infinite k] [FiniteDimensional k L] (h : Model k L) : HasRank k L 3 := by
  obtain ⟨_,_,_,S,self,_⟩ := h
  exact GeneralRank.maximal self

theorem model (z : k) (hz : z^3 = z+1) :
    letI := ModelLie59.ring z hz
    letI := ModelLie59.algebra z hz
    Model k (I → k) := by
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  obtain ⟨b,h,_⟩ := ModelChart59.chart z hz
  apply criterion b h
  apply CubicTorus.restricted (Pi.basisFun k I) (Pi.basisFun k I).span_eq
  intro i
  refine ⟨vec z (pack (ModelData59.squares i)),?_⟩
  apply DFunLike.ext
  intro x
  rw [ad_apply,square_apply,ad_apply,ad_apply]
  exact (ModelLie59.squares z hz i x).symm

theorem note (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K] :
    ∃ (z : K) (hz : z^3 = z+1),
      letI := ModelLie59.ring z hz
      letI := ModelLie59.algebra z hz
      Model K (I → K) ∧ HasRank K (I → K) 3 := by
  obtain ⟨z,hz⟩ := CubicTorus.root K
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  exact ⟨z,hz,model z hz,rank (model z hz)⟩

end LieCharTwo.Note212
