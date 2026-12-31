import LieCharTwo.GlobalExtra

namespace LieCharTwo.Note216

open Module LinearMap AxisSections GlobalBracket

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L} (p : Special T i r t)

def Filter {V : Type*} [LieRing V] [LieAlgebra k V] (L : Submodule k V) (m d : ℕ)
    (g : ℤ → Submodule k V) : Prop :=
  Antitone g ∧ (∀ s t, OddGlobal.Rel (g s) (g t) (g (s+t))) ∧ g (-2) = L ∧ g 3 = ⊥ ∧
  finrank k (FiveFactors.Piece g (-2)) = m-1 ∧
  finrank k (FiveFactors.Piece g (-1)) = 4*m ∧
  finrank k (FiveFactors.Piece g 0) = 6*(m-1)+3+d ∧
  finrank k (FiveFactors.Piece g 1) = 4*m ∧ finrank k (FiveFactors.Piece g 2) = m-1

theorem filtration [IsAlgClosed k] [LieAlgebra.IsSimple k L]
    (q : FullEight.Data T) (h : 3 < n) (u : SwitchRank.Uniform T 2) (ni : i ≠ 0) :
    ∃ (S : Frame k L n) (r : Index n → k) (t : L), Special S i r t ∧
      Filter (⊤ : Submodule k L) (2^(n-1)) 0 (F S i r) ∧
      Filter (envelope k L).toSubmodule (2^(n-1)) (n-3) (GlobalEnvelope.E S i r) := by
  obtain ⟨m,A,d,_,eq,_,_,_,a,b⟩ := Note215Result.note q h
  have z := (eq i ni).symm.trans (u i ni)
  subst m
  obtain ⟨n₀,_,g⟩ := a rfl
  obtain ⟨S,r,t,s⟩ := AxisSections.special d h b ni n₀ g
  have w := GlobalBracket.ends S i r
  have l := GlobalEnvelope.ends s
  exact ⟨S,r,t,s,⟨GlobalBracket.anti s.sections,GlobalBracket.bracket s.sections,w.1,w.2,
    GlobalDimensions.factors s⟩,⟨GlobalEnvelope.anti s,GlobalEnvelope.bracket s,l.1,l.2,
    GlobalExtra.factors s h⟩⟩

end LieCharTwo.Note216
