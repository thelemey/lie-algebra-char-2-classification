import LieCharTwo

/- Open targets only. Nothing in the verified library imports this file. -/
namespace LieCharTwo.Targets
open Module Model
universe u
variable (k : Type u) [Field k] [CharP k 2] [IsAlgClosed k]

include k

/-- 07. Equal multiplicity on the support, allowing missing weights. -/
theorem uniform (A : Model k) {n : ℕ} (h : A.rank n) (T : Frame k A.V n) :
    T.Uniform := by sorry

/-- 19. Nine ordinary classes including all four classes of dimension 14. -/
theorem through14 : ∃ R : Fin 9 → Model k,
    ExactList (fun A => A.dim ≤ 14) R ∧
    (∀ i, (R i).dim = ![3,7,7,8,10,14,14,14,14] i) ∧
    ∀ i, (R i).rank (![2,3,3,2,4,2,3,3,3] i) := by sorry

/-- 15.3. The only remaining numerical input to Note 22. -/
theorem rankTwoNil (A : Model k) (h : A.rank 2)
    (inactive : ∀ S : Frame k A.V 2, ¬S.Active) : A.dim = 3 := by sorry

theorem rankTwoActive (A : Model k) (h : A.rank 2) (T : Frame k A.V 2)
    (hz : T.H ≠ ⊥) : T.Active := T.active_of_nil_case h (rankTwoNil k A h) hz

/-- The upper bound and restrictedness. Attainment is a separate existence claim. -/
theorem note22 (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    T.Uniform ∧ (∃ d ∈ ({1,2,4,8} : Finset ℕ), T.Full d) ∧
    ∀ d, T.Full d → 1 < d → Even d ∧ 2^(d/2) ∣ 2*d ∧
      (envelope k A.V).toSubmodule = LinearMap.range (ad k A.V) :=
  T.note22_of_nil_case h (rankTwoNil k A h)

/-- Only activity remains open in this conjunction. -/
theorem rankTwoLocal (A : Model k) (h : A.rank 2) (T : Frame k A.V 2)
    (hz : T.H ≠ ⊥) : T.SingularSections ∧ T.Active :=
  ⟨rankTwoSections k A h T,rankTwoActive k A h T hz⟩

/-- Scalar characters are constructed from the two local inputs. -/
theorem rankTwoCharacters (A : Model k) (h : A.rank 2) (T : Frame k A.V 2)
    (hz : T.H ≠ ⊥) : Nonempty T.Characters := by
  obtain ⟨sec,act⟩ := rankTwoLocal k A h T hz
  exact Frame.characters_of_sections h sec act

/-- 22. The flag argument is proved, activity remains open. -/
theorem rankTwoFlag (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    ∀ d, T.Full d → d = 1 ∨ (Even d ∧ 2^(d/2) ∣ 2*d) :=
  (Frame.numeric (rankTwoCharacters k A h T)).2.1

/-- 22. Necessary multiplicities. Sharpness comes from the last row of 26. -/
theorem rankTwoBound (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    ∃ d ∈ ({1, 2, 4, 8} : Finset ℕ), T.Full d :=
  (Frame.numeric (rankTwoCharacters k A h T)).2.2

/-- 26. Four concrete models, existence, coverage and ordinary non-isomorphism. -/
theorem rankTwo : RankTwoList k := by sorry

/-- 35. Parameter relation and four isolated classes. -/
theorem dim16 : ∃ R : Param16 k → Model k,
    (∀ A : Model k, A.dim = 16 ↔ ∃ i, A.Iso (R i)) ∧
    ∀ i j, (R i).Iso (R j) ↔ same16 i j := by sorry

/-- 41. At least one maximal frame has trivial zero space. -/
theorem rankThreeZero : ∃ R : Fin 7 → Model k,
    ExactList (ZeroBranch 3) R ∧
    (∀ i, (R i).dim = ![7,7,14,14,14,28,28] i) ∧
    ∀ i, (R i).envDim = ![10,10,17,17,17,31,34] i := by sorry

/-- 48. The rank and centralizer hypotheses are part of the class. -/
theorem dim120 : ∃ R : Fin 3 → Model k,
    ExactList (fun A => A.dim = 120 ∧ ZeroBranch 4 A) R ∧
    ∀ i, (R i).envDim = ![124,127,128] i := by sorry

/-- 39, 42. A numerical consequence, not a classification of parameters. -/
theorem zeroMultiplicity (A : Model k) {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (hr : A.rank n) (T : Frame k A.V n) (hz : T.H = ⊥) (hf : T.Full d) :
    d < n ∨ ∃ s : ℕ, 2 ≤ s ∧ s < n ∧ d = 2^s := by sorry

/-- 71. Lower bounds, not exact counts. -/
theorem fourExamples : ∀ n : ℕ, n = 4 ∨ n = 5 →
    ∃ R : Fin (if n = 4 then 5 else 10) → Model k,
      (∀ i, (R i).rank n ∧ ∃ T : Frame k (R i).V n, T.H = ⊥ ∧ T.Full 4) ∧
      ∀ i j, (R i).Iso (R j) → i = j := by sorry

/-- 82. Existence for each pair of integers. No claim of exhaustion. -/
theorem oddExterior (n m : ℕ) (hm : 3 ≤ m) (hn : m ≤ n) :
    ∃ A : Model k, A.rank n ∧ A.dim = 2^(n+m-1) - m%2 ∧ A.envDim = A.dim + n - m ∧
    ∃ T : Frame k A.V n, T.Full (2^(m-1)) ∧ finrank k T.H = 2^(m-1) - m%2 := by sorry

/-- 30. Numerical branch reduction, before identification of the exceptional models. -/
theorem reduction (A : Model k) :
    ∃ n : ℕ, A.rank n ∧ 2 ≤ n ∧ ∃ T : Frame k A.V n, T.Uniform ∧
      (n = 2 ∨
       ((∃ a : Index n, a ≠ 0 ∧ T.X a = ⊥) ∧
         ∀ b ∈ T.support, T.mult b ∈ ({1, 2, 4} : Finset ℕ)) ∨
       ∃ d, T.Full d ∧ (T.Transitions ∨
         (Even n ∧ (d = 1 ∨ (n = 4 ∧ (d = 2 ∨ d = 4)) ∨ (n = 6 ∧ d = 2))))) := by sorry

/-- 75, 89, 90. Proposed rational-chart formulation of the two parameter bounds. -/
theorem parametrizations (n d : ℕ) (hn : 3 ≤ n) (hd : 2 ≤ d) :
    ChartCover (Model.LinearBranch (k := k) n d) (matrixBudget n d) ∧
    ChartCover (Model.LinearBranch (k := k) n d) (bracketBudget n d) := by sorry

end LieCharTwo.Targets
