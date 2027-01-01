import LieCharTwo.AxisAgree
import LieCharTwo.Note215Result

namespace LieCharTwo.AxisTorus

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionGlue SectionIntrinsic SwitchAxis AxisLift SwitchFrame

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem tor {v : Index n → L} (m : Family p v) :
    Submodule.span k (Set.range v) ≤ T.H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_cases e : j = 0
  · rw [e,m.zero]; exact Submodule.zero_mem _
  exact SectionWeights.sub T j (SectionIntrinsic.mem (m.mark _ e))

theorem diagonal (u : Axis T i) {z : L} (m : z ∈ T.H)
    (b : ∀ j, shift p u z j ^ 2 = shift p u z j) :
    F u z ∈ (frame u).H ∧ (∀ j, ∀ x ∈ (frame u).X j, ⁅F u z,x⁆ = shift p u z j • x) ∧
      ∀ x : L, ⁅F u z,⁅F u z,x⁆⁆ = ⁅F u z,x⁆ := by
  have t (j) (x : L) (a : x ∈ (frame u).X j) : ⁅F u z,x⁆ = shift p u z j • x := by
    rw [SwitchFrame.weight u] at a
    obtain ⟨w,r,rfl⟩ := a
    exact SwitchAxis.tor p u r m
  refine ⟨by rw [SwitchFrame.H]; exact ⟨_,m,rfl⟩,t,fun x => ?_⟩
  have f : x ∈ ⨆ j, (frame u).X j := by rw [(frame u).span_weights]; trivial
  refine Submodule.iSup_induction (frame u).X (motive := fun v =>
    ⁅F u z,⁅F u z,v⁆⁆ = ⁅F u z,v⁆) f ?_ (by simp) ?_
  · intro j y a; rw [t _ _ a,lie_smul,t _ _ a,smul_smul,← sq,b]
  intro y w h r; simp only [lie_add,h,r]

include h rows in
theorem note [LieAlgebra.IsSimple k L] (ni : i ≠ 0) (dimH : finrank k T.H = 3)
    (c : Note215Result.Compatible p) :
    ∃ (u : Axis T i) (t : L) (r : Index n → k),
      (frame u).SelfCentralizing ∧ (frame u).Full 8 ∧ finrank k (frame u).H = 3 ∧
      t ∈ (frame u).H ∧ r i = 1 ∧ (∀ j, r j ^ 2 = r j) ∧
      (∀ j l, r (j+l) = r j + r l) ∧ (∀ j, ∀ x ∈ (frame u).X j, ⁅t,x⁆ = r j • x) ∧
      (∀ x : L, ⁅t,⁅t,x⁆⁆ = ⁅t,x⁆) ∧
      (∀ j, j ≠ 0 → i ≠ j →
        CubicCriterion.RegularPair ((frame u).X i) ((frame u).X j) ∧
        CubicCriterion.RegularPair ((frame u).X j) ((frame u).X i)) ∧
      ∀ x : T.X i, Thin (T.X i) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0 := by
  obtain ⟨v,m,dim,g⟩ := c
  obtain ⟨D,s⟩ := g i ni
  obtain ⟨u,kill⟩ := AxisSpecial.choose p (m.mark i ni).2.1 s
  obtain ⟨z,⟨a,b,t⟩,_⟩ := AxisAgree.agree p h rows ni u m kill dim
  obtain ⟨w,d,l⟩ := diagonal p u (tor p m a) t
  refine ⟨u,F u z,shift p u z,SwitchFrame.self p u,SwitchFrame.full p u,?_,w,?_,t,AxisLift.add p u z,d,l,
    fun j nj e => ⟨AxisPairs.forward p u ni nj e,AxisPairs.reverse p u ni nj e⟩,kill⟩
  · rw [SwitchFrame.H,← (T.H.equivMapOfInjective (F u) (SwitchAxis.bijective u).1).finrank_eq]
    exact dimH
  rw [shift,b,u.fixed,zero_mul,add_zero]

end LieCharTwo.AxisTorus
