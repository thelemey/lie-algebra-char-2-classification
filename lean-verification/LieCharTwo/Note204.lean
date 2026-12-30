import LieCharTwo.SpinChart58
import LieCharTwo.WeightIdeals

namespace LieCharTwo.Note204

open Module SparsePairs CubicCriterion ExtensionSquare ExtensionDerived ExtensionFrame

variable {k E : Type*} [Field k] [CharP k 2] [LieRing E] [LieAlgebra k E]

def Branch (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] : Prop :=
  LieAlgebra.IsSimple k L ∧ ∃ T : Frame k L 3, T.SelfCentralizing ∧ finrank k T.H = 2 ∧ T.Full 8 ∧
    ∀ a d, a ≠ 0 → d ≠ 0 → a ≠ d → RegularPair (T.X a) (T.X d)

def Model (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] : Prop :=
  finrank k L = 58 ∧ finrank k (envelope k L) = 59 ∧ Branch k L

theorem criterion [FiniteDimensional k E] (S : LieIdeal k E) (b : Basis Idx k E)
    (h : TorusFrame.Action b) (t : TorusChart.Tests b) (g : Generators b)
    (p : Witness S (TorusChart.tor b 2)) (cl : ∀ x y : E, ⁅x,y⁆ ∈ S) : Model k S := by
  have full := ExtensionFrame.full S b h p cl
  have pairs := ExtensionFrame.pairs S b h p cl t
  have self := ExtensionFrame.self S b h p
  have simple := WeightIdeals.simple (frame S b p h) self full (by decide) pairs
    (ExtensionSquare.faithful S p) (ExtensionDerived.perfect S b h g p)
  have size : finrank k E = 59 := by
    rw [b.equivFun.finrank_eq,Module.finrank_pi,Fintype.card_congr SparsePairs.order]
    exact Fintype.card_fin 59
  have d : finrank k S = 58 := by have t := dimension S p; omega
  refine ⟨d,?_,simple,frame S b p h,self,?_,full,pairs⟩
  · change finrank k (envelope k S).toSubmodule = 59
    rw [ExtensionSquare.image S p,LinearMap.finrank_range_of_inj (ExtensionSquare.injective S p),size]
  have e := (frame S b p h).dim_full full
  rw [d] at e
  omega

theorem model (z : k) (hz : z^3 = z+1) :
    letI := SpinLie58.ring z hz
    letI := SpinLie58.algebra z hz
    Model k (SpinCut58.ideal z hz) := by
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  obtain ⟨b,h,t,g,p⟩ := SpinChart58.witness z hz
  exact criterion _ b h t g p (SpinCut58.closed z hz)

theorem rank [Infinite k] [FiniteDimensional k E] (h : Branch k E) : HasRank k E 3 := by
  obtain ⟨_,S,self,_⟩ := h
  exact GeneralRank.maximal self

theorem note (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K] :
    ∃ (z : K) (hz : z^3 = z+1),
      letI := SpinLie58.ring z hz
      letI := SpinLie58.algebra z hz
      Model K (SpinCut58.ideal z hz) ∧ HasRank K (SpinCut58.ideal z hz) 3 := by
  obtain ⟨z,hz⟩ := CubicTorus.root K
  letI := SpinLie58.ring z hz
  letI := SpinLie58.algebra z hz
  exact ⟨z,hz,model z hz,rank (model z hz).2.2⟩

end LieCharTwo.Note204
