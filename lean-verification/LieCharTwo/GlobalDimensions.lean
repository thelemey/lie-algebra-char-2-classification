import LieCharTwo.GlobalCount

namespace LieCharTwo.GlobalDimensions

open Module AxisSections GlobalSection GlobalCount GlobalMember GlobalStep GlobalBracket

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L} (p : Special T i r t)

include p

theorem even (j : Index n) (n : j ≠ 0) (e : r j = 0) :
    finrank k (middle T i j) = 7 ∧ finrank k (high T i j) = 1 := by
  obtain ⟨U,l,w,B,Z,g,_,⟨d⟩⟩ := p.sections j j
  subst j
  have z : l ≠ 0 := fun h => n (by rw [h,map_zero])
  rw [middle,high,if_neg n,if_neg n]
  exact (GlobalStab.sizes d z e).symm

theorem odd (j : Index n) (e : r j = 1) :
    finrank k (T.X j) = 8 ∧ finrank k (GlobalThin.K T j) = 4 := by
  have z : j ≠ 0 := fun u => zero_ne_one ((GlobalCount.zero p).symm.trans (u ▸ e))
  obtain ⟨U,l,w,B,Z,g,_,⟨d⟩⟩ := p.sections j j
  subst j
  exact ⟨p.full.2 _ z,GlobalThin.odd_size d e⟩

theorem steps :
    let m := (2:ℕ)^(n-1)
    finrank k (F T i r (-2)) = 3 + (m-1)*8 + m*8 ∧
    finrank k (F T i r (-1)) = 3 + (m-1)*7 + m*8 ∧
    finrank k (F T i r 0) = 3 + (m-1)*7 + m*4 ∧
    finrank k (F T i r 1) = 0 + (m-1)*1 + m*4 ∧
    finrank k (F T i r 2) = 0 + (m-1)*1 + m*0 := by
  have h : finrank k (T.X 0) = 3 := p.dim
  have z := GlobalCount.zero p
  have f (j : Index n) (a : j ≠ 0) : finrank k (T.X j) = 8 := p.full.2 _ a
  have bot : finrank k (⊥ : Submodule k L) = 0 := by simp
  -- Simplify the submodule equality before passing to the dimension of its carrier.
  have dim_of {A B : Submodule k L} {d : ℕ} (v : finrank k B = d) (w : A = B) :
      finrank k A = d := by rw [w]; exact v
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    rw [GlobalCount.dimension]
    apply GlobalCount.sum p
    · first | refine dim_of h ?_ | refine dim_of bot ?_
      simp [piece,z,middle,high]
    · intro j a e
      first
        | refine dim_of (f j a) ?_
        | refine dim_of (even p j a e).1 ?_
        | refine dim_of (even p j a e).2 ?_
      simp [piece,e]
    · intro j e
      first
        | refine dim_of (odd p j e).1 ?_
        | refine dim_of (odd p j e).2 ?_
        | refine dim_of bot ?_
      simp [piece,e]

theorem factors :
    let m := (2:ℕ)^(n-1)
    let g := F T i r
    finrank k (FiveFactors.Piece g (-2)) = m-1 ∧
    finrank k (FiveFactors.Piece g (-1)) = 4*m ∧
    finrank k (FiveFactors.Piece g 0) = 6*(m-1)+3 ∧
    finrank k (FiveFactors.Piece g 1) = 4*m ∧ finrank k (FiveFactors.Piece g 2) = m-1 := by
  have e := FiveFactors.dim (F T i r) (anti p.sections)
  have f : finrank k (FiveFactors.Piece (F T i r) (-2)) + finrank k (F T i r (-1)) =
      finrank k (F T i r (-2)) := e (-2)
  have g : finrank k (FiveFactors.Piece (F T i r) (-1)) + finrank k (F T i r 0) =
      finrank k (F T i r (-1)) := e (-1)
  have h : finrank k (FiveFactors.Piece (F T i r) 0) + finrank k (F T i r 1) =
      finrank k (F T i r 0) := e 0
  have j : finrank k (FiveFactors.Piece (F T i r) 1) + finrank k (F T i r 2) =
      finrank k (F T i r 1) := e 1
  have l : finrank k (FiveFactors.Piece (F T i r) 2) + finrank k (F T i r 3) =
      finrank k (F T i r 2) := e 2
  rw [(ends T i r).2,finrank_bot] at l
  obtain ⟨a,b,c,d,w⟩ := steps p
  dsimp only
  omega

end LieCharTwo.GlobalDimensions
