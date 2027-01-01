import LieCharTwo.GlobalEnvelope

namespace LieCharTwo.GlobalExtra

open Module LinearMap AxisSections GlobalBracket

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L} (p : Special T i r t)
  [LieAlgebra.IsSimple k L]

open GlobalEnvelope

include p

theorem overlap (s : ℤ) (h : s ≤ 0) :
    Submodule.span k (Set.range T.op) ⊓ (F T i r s).map (ad k L) = T.H.map (ad k L) := by
  apply le_antisymm
  · rw [← FrameDimension.overlap T p.self]
    exact inf_le_inf_left _ (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  have f : T.H ≤ F T i r 0 := by
    refine le_trans ?_ (le_iSup (GlobalStep.piece T i r 0) 0)
    simp [GlobalStep.piece,GlobalMember.middle,GlobalCount.zero p,Frame.H]
  exact le_inf (FrameDiagonal.toral T p.self)
    (Submodule.map_mono (f.trans (GlobalBracket.anti p.sections h)))

theorem lower (s : ℤ) (h : s ≤ 0) : finrank k (E T i r s) + 3 = finrank k (F T i r s) + n := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span k (Set.range T.op)) ((F T i r s).map (ad k L))
  rw [overlap p s h,← (T.H.equivMapOfInjective (ad k L) simple_ad_injective).finrank_eq,p.dim,
    finrank_span_eq_card T.independent,Fintype.card_fin,
    ← ((F T i r s).equivMapOfInjective (ad k L) simple_ad_injective).finrank_eq] at t
  rw [E,tor,if_pos h,t,add_comm n]

omit p in
theorem upper (T : Frame k L n) (i : Index n) (r : Index n → k) (s : ℤ) (h : 0 < s) :
    finrank k (E T i r s) = finrank k (F T i r s) := by
  rw [E,tor,if_neg (not_le.mpr h),sup_eq_right.mpr bot_le,
    ← ((F T i r s).equivMapOfInjective (ad k L) simple_ad_injective).finrank_eq]

theorem factors (h : 3 < n) :
    let m := (2:ℕ)^(n-1)
    let g := E T i r
    finrank k (FiveFactors.Piece g (-2)) = m-1 ∧
    finrank k (FiveFactors.Piece g (-1)) = 4*m ∧
    finrank k (FiveFactors.Piece g 0) = 6*(m-1)+3+(n-3) ∧
    finrank k (FiveFactors.Piece g 1) = 4*m ∧ finrank k (FiveFactors.Piece g 2) = m-1 := by
  have e := FiveFactors.dim (E T i r) (GlobalEnvelope.anti p)
  have f : finrank k (FiveFactors.Piece (E T i r) (-2)) + finrank k (E T i r (-1)) =
      finrank k (E T i r (-2)) := e (-2)
  have g : finrank k (FiveFactors.Piece (E T i r) (-1)) + finrank k (E T i r 0) =
      finrank k (E T i r (-1)) := e (-1)
  have z : finrank k (FiveFactors.Piece (E T i r) 0) + finrank k (E T i r 1) =
      finrank k (E T i r 0) := e 0
  have j : finrank k (FiveFactors.Piece (E T i r) 1) + finrank k (E T i r 2) =
      finrank k (E T i r 1) := e 1
  have l : finrank k (FiveFactors.Piece (E T i r) 2) + finrank k (E T i r 3) =
      finrank k (E T i r 2) := e 2
  rw [(GlobalEnvelope.ends p).2,finrank_bot] at l
  have a := lower p (-2) (by decide)
  have b := lower p (-1) (by decide)
  have c := lower p 0 (by decide)
  have d := upper T i r 1 (by decide)
  have w := upper T i r 2 (by decide)
  obtain ⟨u,v,x,y,q⟩ := GlobalDimensions.steps p
  dsimp only
  omega

end LieCharTwo.GlobalExtra
