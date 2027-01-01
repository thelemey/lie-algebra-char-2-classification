import LieCharTwo.EvenShift

namespace LieCharTwo.EvenSquare

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalMaps GlobalStab GlobalThin


open AxisSections

include d in
theorem scalar (nj : j ≠ 0) (e : r (U j) = 0) (b : x ∈ K T (U j)) :
    ∃ c : k, ∀ l, r (U l) = 1 → ∀ y ∈ T.X (U l), ⁅x,⁅x,y⁆⁆ = c • y := by
  let X := elem d ((GlobalThin.maps d nj).sub b)
  have nx : d.N j X = 0 := ((GlobalThin.maps d nj).test ((GlobalThin.maps d nj).sub b)).mp b
  have p := d.layers.data
  have w := (SpecialForms.row d.G p nj ((d.parity j).trans e) X nx).2
  have m := d.sub _ ((GlobalThin.maps d nj).sub b)
  refine ⟨d.G.χ FanoDirections.a (d.G.sqr X),fun l z y h => ?_⟩
  have n := d.sub _ h
  apply d.eq (d.alg.lie_mem m (d.alg.lie_mem m n)) (d.alg.smul_mem _ n)
  rw [d.lie _ m _ (d.alg.lie_mem m n),d.lie _ m _ n,map_smul]
  change ⁅(X : Q),⁅(X : Q),d.f y⁆⁆ = _
  rw [← d.G.restricted]
  conv_lhs => rw [w,smul_lie,d.G.act _ p.torus.1 _ _ (GlobalSection.mem d h),d.parity,z,one_smul]

variable {t : L} (h : Special T i r t) (u : EvenCentral.J r)

include h in
theorem common (b : x ∈ K T u.val) : ∃ c : k, ∀ y ∈ EvenShift.M T r, ⁅x,⁅x,y⁆⁆ = c • y := by
  obtain ⟨v,nv,ev⟩ := u
  obtain ⟨U,j,l,B,Z,g,_,⟨d⟩⟩ := h.sections v i
  subst v
  obtain ⟨c,m⟩ := scalar d (fun w => nv (by rw [w,map_zero])) ev b
  have r₀ := m FanoDirections.a (by rw [d.axis,h.axis])
  rw [d.axis] at r₀
  obtain ⟨z,hz,nz⟩ : ∃ z ∈ T.X i, z ≠ 0 := by
    have e := (GlobalDimensions.odd h i h.axis).1
    haveI : Nontrivial (T.X i) := finrank_pos_iff.mp (by omega : 0 < finrank k (T.X i))
    obtain ⟨z,n⟩ := exists_ne (0 : T.X i)
    exact ⟨z,z.property,fun a => n (Subtype.ext a)⟩
  refine ⟨c,fun y my => EvenShift.all (P := fun w => ⁅x,⁅x,w⁆⁆ = c • w) my (by simp) ?_ ?_⟩
  · intro s t p q; rw [lie_add,lie_add,p,q,smul_add]
  intro a ha w hw
  obtain ⟨V,p,q,C,D,g,f,⟨d'⟩⟩ := h.sections (U j) a
  subst a
  have np : p ≠ 0 := fun l => nv (by rw [← g,l,map_zero])
  have ep : r (V p) = 0 := by rw [g,ev]
  have bp : x ∈ K T (V p) := by rw [g]; exact b
  obtain ⟨c',m'⟩ := scalar d' np ep bp
  have r₁ := m' FanoDirections.a (by rw [d'.axis,h.axis])
  rw [d'.axis] at r₁
  rw [smul_left_injective k nz ((r₀ _ hz).symm.trans (r₁ _ hz))]
  exact m' q ha _ (GlobalThin.sub _ _ hw)

end LieCharTwo.EvenSquare
