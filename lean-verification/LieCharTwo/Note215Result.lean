import LieCharTwo.SectionRoot
import LieCharTwo.SectionSpan

namespace LieCharTwo.Note215Result

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionGlue SectionRoot SwitchRank

def Compatible (p : Data T) :=
  ∃ v, Family p v ∧ finrank k (Submodule.span k (Set.range v)) = 2 ∧
    ∀ i, i ≠ 0 → ∃ D, Rule T i (v i) D

include h rows in
theorem compatible (dim : finrank k T.H = 3) : Compatible p := by
  obtain ⟨v,f⟩ := family p h rows
  exact ⟨v,f,SectionSpan.plane p h f dim,fun i ni => rule p h rows ni (f.mark i ni)⟩

include h p in
theorem note [LieAlgebra.IsSimple k L] :
    ∃ (m : ℕ) (S : Frame k L n) (q : Data S), 1 ≤ m ∧ Uniform T m ∧ Uniform S m ∧
      (m = 1 → Even (finrank k S.H)) ∧ (2 ≤ m → finrank k S.H = m + 1) ∧
      (m = 2 → finrank k S.H = 3 ∧ finrank k L = 8*2^n-5 ∧ Compatible q) ∧
      ∀ U : I →+ Index n, Function.Injective U → Note215.Row q U m := by
  obtain ⟨m,S,q,a,b,c,d,e,t,r⟩ := Note215.dimensions p h
  refine ⟨m,S,q,a,b,c,d,e,fun z => ?_,r⟩
  subst m
  have g := t rfl
  exact ⟨g.1,g.2,compatible q h r g.1⟩

end LieCharTwo.Note215Result
