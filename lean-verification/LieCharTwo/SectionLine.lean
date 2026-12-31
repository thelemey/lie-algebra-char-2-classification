import LieCharTwo.SectionKernel

namespace LieCharTwo.SectionLine

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  PencilSwitch PencilNormal PencilGeneric PencilMaximum PencilLocal PencilTwist SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n}
  [IsAlgClosed k]

open SectionChart PencilCoordinates PencilPropagation

variable (d : Chart p U Q) {i j l : I} {x y : L}

open SectionKernel

def Line (X : Submodule k L) (v : L) : Prop :=
  ∀ x ∈ X, Thin X x → ∀ y ∈ X, ∃ t : k, ⁅x,y⁆ = t • v

variable (g : PencilLabels.Free i j l)

include g in
theorem lift {v : L} (m : v ∈ H T U) (a : d.G.χ i (d.f v) = 0)
    (b : d.G.χ j (d.f v) = 1) (c : d.G.χ l (d.f v) = d.b.β i l / d.b.β i j) :
    ∀ r, p.χ (U r) (d.b.β i j • v) = d.b.β i r := by
  let w := d.b.β i j • v
  have x : p.χ (U i) w = d.b.β i i := by
    unfold w
    rw [d.b.diag,map_smul,← value d m g.1,a,smul_zero]
  have y : p.χ (U j) w = d.b.β i j := by
    unfold w
    rw [map_smul,← value d m g.2.1,b,smul_eq_mul,mul_one]
  have z : p.χ (U l) w = d.b.β i l := by
    unfold w
    rw [map_smul,← value d m g.2.2.1,c,smul_eq_mul,mul_div_cancel₀ _ (d.b.nz _ _ (first g))]
  have sum (u t) (f : p.χ (U u) w = d.b.β i u) (e : p.χ (U t) w = d.b.β i t) :
      p.χ (U (u+t)) w = d.b.β i (u+t) := by rw [map_add,p.sum,d.b.add,f,e]
  intro r
  rcases PencilZero.span _ _ _ g r with h|h|h|h|h|h|h|h <;> rw [h]
  · simpa only [PencilSwitch.cancel] using sum _ _ x x
  · exact x
  · exact y
  · exact z
  · exact sum _ _ x y
  · exact sum _ _ x z
  · exact sum _ _ y z
  exact sum _ _ x (sum _ _ y z)

theorem direction (ni : i ≠ 0) : ∃ v ∈ H T U, Line (T.X (U i)) v ∧
    ∀ r, p.χ (U r) v = d.b.β i r := by
  obtain ⟨j,ij⟩ := other i ni
  obtain ⟨l,g⟩ := basis _ _ ij
  obtain ⟨_,_,_,w,t,a,b,c,r⟩ := d.res _ _ _ g
  change w ∈ d.S.H at t
  rw [torus d] at t
  obtain ⟨v,m,rfl⟩ := t
  refine ⟨_,(H T U).smul_mem _ m,?_,lift d g m a b c⟩
  intro x hx z y hy
  let X : T.X (U i) := ⟨x,hx⟩
  have u : mainOp d.b i (mapRoot d ni X) = 0 := by
    rw [← SectionKernel.act,show op d ni X = 0 from (criterion d ni X).mp z,map_zero]
  let Y : d.S.X i := ⟨d.f y,on_root d ni hy⟩
  let q := PencilTable.form d.S.X d.G.χ i j (mapRoot d ni X) Y
  have v₁ : ⁅d.f x,d.f y⁆ = q • d.f v := (r _ u).1 Y
  have p₁ := inside ni hx
  have p₂ := inside ni hy
  refine ⟨q / d.b.β i j,?_⟩
  rw [smul_smul,div_mul_cancel₀ _ (d.b.nz _ _ ij)]
  apply SectionChart.eq d ((alg T U).lie_mem p₁ p₂) ((space T U).smul_mem _ (SectionImage.inside U m))
  rw [d.image.lie _ p₁ _ p₂,map_smul,v₁]

include d in
theorem witness (ni : i ≠ 0) : ∃ x ∈ T.X (U i), Thin (T.X (U i)) x ∧ x ≠ 0 := by
  have n : ker (op d ni) ≠ ⊥ := by
    intro e
    have a := (SectionKernel.image d ni).2
    rw [e,finrank_bot] at a
    omega
  obtain ⟨x,hx,e⟩ := (Submodule.ne_bot_iff _).mp n
  exact ⟨x,x.property,(criterion d ni x).mpr hx,fun w => e (Subtype.ext w)⟩

end LieCharTwo.SectionLine
