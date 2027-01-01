import LieCharTwo.AxisMap
import LieCharTwo.GlobalSection
import LieCharTwo.AxisPencil

namespace LieCharTwo.AxisSections

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionGlue SectionIntrinsic SwitchAxis AxisLift SwitchFrame GlobalSection

variable (ni : i ≠ 0) (u : Axis T i) {v : Index n → L} (m : Family p v)
  (dim : finrank k (Submodule.span k (Set.range v)) = 2)
  {z : L} (hz : z ∈ Submodule.span k (Set.range v)) (ez : p.χ i z = 1)
  (r : ∀ j, shift p u z j ^ 2 = shift p u z j)
  (kill : ∀ x : T.X i, Thin (T.X i) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0)

include h rows ni m dim hz ez r kill in
theorem cover (size : finrank k T.H = 3) : Cover (frame u) i (shift p u z) := by
  intro j l
  obtain ⟨U,inj,e,⟨x,g⟩,⟨y,f⟩⟩ := AxisCover.cover h ni j l
  subst i
  obtain ⟨d⟩ := SectionChart.make p U inj (rows U inj)
  obtain ⟨_,_,_,_,_,_,c,_⟩ := rows U inj
  have b := (c le_rfl).1
  have na : FanoDirections.a ≠ 0 := by decide
  obtain ⟨t,s,D⟩ := AxisData.layers d na u kill (AxisMap.dimension d b size)
  refine ⟨U,x,y,alg T U,ideal U p,g,f,?_⟩
  exact ⟨inj,rfl,alg T U,d.f,d.image.onto,fun {_ _} a b => SectionChart.eq d a b,d.image.lie,
    AxisMap.inside u b,AxisData.W d na u,AxisData.G d na u,AxisData.N d na u,
    AxisData.label d na u,t,s,D,AxisPencil.all d na u D.data,AxisMap.image d na u b,AxisData.agree d na u m dim hz ez r kill D.data.torus⟩

structure Special (T : Frame k L n) (i : Index n) (r : Index n → k) (t : L) : Prop where
  self : T.SelfCentralizing
  full : T.Full 8
  dim : finrank k T.H = 3
  tor : t ∈ T.H
  axis : r i = 1
  bit : ∀ j, r j ^ 2 = r j
  add : ∀ j l, r (j+l) = r j + r l
  act : ∀ j, ∀ x ∈ T.X j, ⁅t,x⁆ = r j • x
  idem : ∀ x : L, ⁅t,⁅t,x⁆⁆ = ⁅t,x⁆
  sections : Cover T i r

include h rows ni in
theorem special [LieAlgebra.IsSimple k L] (size : finrank k T.H = 3)
    (c : Note215Result.Compatible p) : ∃ (S : Frame k L n) (r : Index n → k) (t : L), Special S i r t := by
  obtain ⟨v,m,dim,g⟩ := c
  obtain ⟨D,s⟩ := g i ni
  obtain ⟨u,kill⟩ := AxisSpecial.choose p (m.mark i ni).2.1 s
  obtain ⟨z,⟨a,b,t⟩,_⟩ := AxisAgree.agree p h rows ni u m kill dim
  obtain ⟨w,d,l⟩ := AxisTorus.diagonal p u (AxisTorus.tor p m a) t
  refine ⟨frame u,shift p u z,F u z,SwitchFrame.self p u,SwitchFrame.full p u,?_,w,?_,t,
    AxisLift.add p u z,d,l,cover p h rows ni u m dim a b t kill size⟩
  · rw [SwitchFrame.H,← (T.H.equivMapOfInjective (F u) (SwitchAxis.bijective u).1).finrank_eq]
    exact size
  rw [shift,b,u.fixed,zero_mul,add_zero]

end LieCharTwo.AxisSections
