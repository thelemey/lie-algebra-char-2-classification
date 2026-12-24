import LieCharTwo.NilTwo

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L]

/-- Note 22 for an arbitrary maximal torus of a simple algebra of absolute rank two. -/
theorem note22 (T : Frame k L 2) (rank : HasRank k L 2) :
    T.Uniform ∧ (∃ d ∈ ({1,2,4,8} : Finset ℕ), T.Full d) ∧
    ∀ d, T.Full d → 1 < d → Even d ∧ 2^(d/2) ∣ 2*d ∧
      (envelope k L).toSubmodule = range (ad k L) :=
  T.note22_of_nil_case rank (rank_two_nil rank)

theorem one_iff_three (T : Frame k L 2) (rank : HasRank k L 2) : T.Full 1 ↔ finrank k L = 3 := by
  rw [← T.zero_iff_three rank]
  refine ⟨fun h => ?_,T.zero_full⟩
  by_contra ne
  have act := T.active_of_nil_case rank (rank_two_nil rank) ne
  have even := ((note22_active rank act).2.1 1 h).1
  simp at even

theorem restricted_iff_big (T : Frame k L 2) (rank : HasRank k L 2) {d : ℕ} (h : T.Full d) :
    (envelope k L).toSubmodule = range (ad k L) ↔ 1 < d := by
  refine ⟨fun e => ?_,fun big => ((T.note22 rank).2.2 d h big).2.2⟩
  have hd := h.1
  have ev := ((note22_active rank ((T.active_iff_restricted rank).mpr e)).2.1 d h).1
  obtain ⟨m,hm⟩ := ev
  omega

end LieCharTwo.Frame

namespace LieCharTwo.Targets
open Module Model
universe u
variable (k : Type u) [Field k] [CharP k 2] [IsAlgClosed k]

include k

/-- 15.3. All maximal frames inactive. -/
theorem rankTwoNil (A : Model k) (h : A.rank 2)
    (inactive : ∀ S : Frame k A.V 2, ¬S.Active) : A.dim = 3 := Frame.rank_two_nil h inactive

theorem rankTwoActive (A : Model k) (h : A.rank 2) (T : Frame k A.V 2)
    (hz : T.H ≠ ⊥) : T.Active := T.active_of_nil_case h (rankTwoNil k A h) hz

/-- The upper bound and restrictedness. Attainment is a separate existence claim. -/
theorem note22 (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    T.Uniform ∧ (∃ d ∈ ({1,2,4,8} : Finset ℕ), T.Full d) ∧
    ∀ d, T.Full d → 1 < d → Even d ∧ 2^(d/2) ∣ 2*d ∧
      (envelope k A.V).toSubmodule = LinearMap.range (ad k A.V) :=
  T.note22 h

/-- Both local inputs for the construction of characters. -/
theorem rankTwoLocal (A : Model k) (h : A.rank 2) (T : Frame k A.V 2)
    (hz : T.H ≠ ⊥) : T.SingularSections ∧ T.Active :=
  ⟨rankTwoSections k A h T,rankTwoActive k A h T hz⟩

/-- Scalar characters are constructed from the two local inputs. -/
theorem rankTwoCharacters (A : Model k) (h : A.rank 2) (T : Frame k A.V 2)
    (hz : T.H ≠ ⊥) : Nonempty T.Characters := by
  obtain ⟨sec,act⟩ := rankTwoLocal k A h T hz
  exact Frame.characters_of_sections h sec act

/-- 22. Parity and divisibility. -/
theorem rankTwoFlag (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    ∀ d, T.Full d → d = 1 ∨ (Even d ∧ 2^(d/2) ∣ 2*d) :=
  (Frame.numeric (rankTwoCharacters k A h T)).2.1

/-- 22. Necessary multiplicities. Sharpness comes from the last row of 26. -/
theorem rankTwoBound (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    ∃ d ∈ ({1, 2, 4, 8} : Finset ℕ), T.Full d :=
  (Frame.numeric (rankTwoCharacters k A h T)).2.2

end LieCharTwo.Targets
