import LieCharTwo.SectionKernel

namespace LieCharTwo.SectionSquare

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  PencilSwitch PencilNormal PencilGeneric PencilMaximum PencilLocal PencilTwist SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n}
  [IsAlgClosed k]

open SectionChart PencilCoordinates PencilPropagation

variable (d : Chart p U Q) {i j l : I} {x y : L}

open SectionKernel

def On (Y : Submodule k L) (x v : L) : Prop := ∀ y ∈ Y, ⁅x,⁅x,y⁆⁆ = ⁅v,⁅v,y⁆⁆

omit [FiniteDimensional k L] [IsAlgClosed k] in
include k in
theorem reduce (x v y : L) (a : ⁅x,v⁆ = 0) (b : ⁅x+v,⁅x+v,y⁆⁆ = 0) :
    ⁅x,⁅x,y⁆⁆ = ⁅v,⁅v,y⁆⁆ := by
  have t := leibniz_lie x v y
  rw [a,zero_lie,zero_add] at t
  rw [add_lie,add_lie,lie_add,lie_add,t,add_assoc,← add_assoc ⁅v,⁅x,y⁆⁆,
    double_zero k,zero_add] at b
  exact add_right_cancel (b.trans (double_zero k ⁅v,⁅v,y⁆⁆).symm)

include d in
theorem choose (ij : Pair i j) :
    ∃ z ∈ T.X (U i), (∃ x ∈ T.X (U i), Thin (T.X (U i)) x ∧ ⁅x,z⁆ ≠ 0) ∧
      ∀ x ∈ T.X (U i), Thin (T.X (U i)) x → On (space T U) x ⁅x,z⁆ := by
  have ni := ij.1
  obtain ⟨v,f,n,g⟩ := SpecialVector.choose d.G d.regular d.b d.res ij
  obtain ⟨z,rfl⟩ := (bijective d ni).2 v
  refine ⟨z,z.property,?_,?_⟩
  · have t : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact n (LinearMap.ext h)
    obtain ⟨x,hx⟩ := t
    obtain ⟨y,e⟩ := (bijective d ni).2 x.val
    have m := (g x).1
    rw [← e] at m
    have th : Thin (d.S.X i) x.val := by
      obtain ⟨l,a⟩ := basis _ _ ij
      exact (SectionRadical.iff_ker d.G d.regular d.b a d.res x.val).mpr x.property
    rw [← e] at th
    refine ⟨y,y.property,(thin d ni y.property).mpr th,fun w => ?_⟩
    change d.G.χ j ⁅d.f y,d.f z⁆ = f x at m
    rw [← d.image.lie _ (inside ni y.property) _ (inside ni z.property),w,map_zero,map_zero] at m
    exact hx m.symm
  intro x mx tx y my
  let X : T.X (U i) := ⟨x,mx⟩
  have r : mapRoot d ni X ∈ ker (mainOp d.b i) := by
    rw [mem_ker,← SectionKernel.act,show op d ni X = 0 from (criterion d ni X).mp tx,map_zero]
  have w : d.G.sqr (d.f x + ⁅d.f z,d.f x⁆) = 0 := (g ⟨_,r⟩).2.2
  have a := inside ni mx
  have b := inside ni z.property
  have c : ⁅x,(z : L)⁆ ∈ space T U := (alg T U).lie_mem a b
  rw [PencilJacobi.symm (k := k) (d.f z),← d.image.lie _ a _ b,← map_add] at w
  have e : ⁅x,⁅x,(z : L)⁆⁆ = 0 := by
    rw [← lie_skew,p.act _ (T.same_mem_H mx z.property) _ _ mx,
      FullEight.diagonal p mx z.property,zero_smul,neg_zero]
  refine reduce (k := k) _ _ _ e ?_
  have h := (space T U).add_mem a c
  have u : ⁅x+⁅x,(z : L)⁆,y⁆ ∈ space T U := (alg T U).lie_mem h my
  apply SectionChart.eq d ((alg T U).lie_mem h u) ((space T U).zero_mem)
  rw [d.image.lie _ h _ u,d.image.lie _ h _ my,← d.G.restricted,w,zero_lie,map_zero]

end LieCharTwo.SectionSquare
