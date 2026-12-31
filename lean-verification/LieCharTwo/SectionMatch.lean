import LieCharTwo.SectionIntrinsic

namespace LieCharTwo.SectionMatch

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionIntrinsic

omit [FiniteDimensional k L] in
include p in
theorem same {v x z w : L} (m : Mark T i v) (ni : i ≠ 0) (nj : j ≠ 0) (e : i ≠ j)
    (a : x ∈ T.X i) (t : Thin (T.X i) x) (b : z ∈ T.X i) (c : w ∈ T.X i)
    (u : On (T.X j) x ⁅x,z⁆) (r : On (T.X j) x ⁅x,w⁆) : ⁅x,z⁆ = ⁅x,w⁆ := by
  obtain ⟨y,l,n⟩ := FullEight.nonzero p nj
  have g := (u y l).symm.trans (r y l)
  have f (h : L) (s : h ∈ T.H) : ⁅h,⁅h,y⁆⁆ = p.χ j h ^ 2 • y := by
    rw [p.act _ s _ _ l,lie_smul,p.act _ s _ _ l,smul_smul,pow_two]
  rw [f _ (T.same_mem_H a b),f _ (T.same_mem_H a c)] at g
  have q := SwitchCurve.square_inj (smul_left_injective k n g)
  obtain ⟨d,o⟩ := m.1 _ a t _ b
  obtain ⟨s,w'⟩ := m.1 _ a t _ c
  rw [o,w',map_smul,map_smul,smul_eq_mul,smul_eq_mul] at q
  rw [o,w',mul_right_cancel₀ (SectionIntrinsic.nonzero p m ni nj e) q]

include h rows in
theorem pair (ni : i ≠ 0) (nj : j ≠ 0) (e : i ≠ j) (l : Index n) :
    ∃ z ∈ T.X i, (∃ x ∈ T.X i, Thin (T.X i) x ∧ ⁅x,z⁆ ≠ 0) ∧
      ∀ x ∈ T.X i, Thin (T.X i) x → On (T.X j) x ⁅x,z⁆ ∧ On (T.X l) x ⁅x,z⁆ := by
  obtain ⟨U,inj,u,v,w,f⟩ := SectionEmbed.through h ni nj e l
  obtain ⟨d⟩ := SectionChart.make p U inj (rows U inj)
  have incl (r : I) : T.X (U r) ≤ space T U := by
    by_cases t : r = 0
    · obtain ⟨_,_,_,_,_,_,c,_⟩ := rows U inj
      rw [t,map_zero]
      change T.H ≤ space T U
      rw [← (c le_rfl).1]
      exact fun _ a => SectionImage.inside U a
    exact inside t
  have ab : PencilTwist.Pair a b := by unfold PencilTwist.Pair; decide
  obtain ⟨z,m,ne,g⟩ := SectionSquare.choose d ab
  rw [u] at m ne g
  refine ⟨z,m,ne,fun x a t => ?_⟩
  rw [← v,← f]
  exact ⟨fun y l => g x a t y (incl _ l),fun y l => g x a t y (incl _ l)⟩

include h rows in
theorem simultaneous (ni : i ≠ 0) (v : L) (m : Mark T i v) :
    ∃ z ∈ T.X i, (∃ x ∈ T.X i, Thin (T.X i) x ∧ ⁅x,z⁆ ≠ 0) ∧
      ∀ x ∈ T.X i, Thin (T.X i) x → ∀ y : L, ⁅x,⁅x,y⁆⁆ = ⁅⁅x,z⁆,⁅⁅x,z⁆,y⁆⁆ := by
  obtain ⟨j,nj,e⟩ := SectionEmbed.other h i
  obtain ⟨z,b,u,g⟩ := pair p h rows ni nj e j
  refine ⟨z,b,u,fun x a t y => ?_⟩
  have q : y ∈ ⨆ l, T.X l := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X
    (motive := fun r => ⁅x,⁅x,r⁆⁆ = ⁅⁅x,z⁆,⁅⁅x,z⁆,r⁆⁆) q ?_ (by simp) ?_
  · intro l y c
    obtain ⟨w,o,_,r⟩ := pair p h rows ni nj e l
    obtain ⟨u,d⟩ := r x a t
    rw [same p m ni nj e a t b o (g x a t).1 u]
    exact d y c
  intro r s q f
  simp only [lie_add,q,f]

end LieCharTwo.SectionMatch
