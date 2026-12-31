import LieCharTwo.SectionChart

namespace LieCharTwo.SectionKernel

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  PencilSwitch PencilNormal PencilGeneric PencilMaximum PencilLocal PencilTwist SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n}
  [IsAlgClosed k]

open SectionChart PencilCoordinates PencilPropagation

variable (d : Chart p U Q) {i j l : I} {x y : L}

noncomputable def mapRoot (ni : i ≠ 0) : T.X (U i) →ₗ[k] d.S.X i :=
  (d.f.comp (T.X (U i)).subtype).codRestrict (d.S.X i) (fun x => on_root d ni x.property)

theorem bijective (ni : i ≠ 0) : Function.Bijective (mapRoot d ni) := by
  constructor
  · intro x y g
    apply Subtype.ext
    exact SectionChart.eq d (inside ni x.property) (inside ni y.property) (congrArg Subtype.val g)
  intro x
  have t : (x : Q) ∈ (T.X (U i)).map d.f := by
    exact (root_map d ni).le x.property
  obtain ⟨y,m,e⟩ := t
  exact ⟨⟨y,m⟩,Subtype.ext e⟩

noncomputable def changeRoot (ni : i ≠ 0) : T.X (U i) ≃ₗ[k] d.S.X i :=
  LinearEquiv.ofBijective (mapRoot d ni) (bijective d ni)

noncomputable def op (ni : i ≠ 0) : End k (T.X (U i)) :=
  (changeRoot d ni).symm.toLinearMap.comp ((mainOp d.b i).comp (mapRoot d ni))

theorem act (ni : i ≠ 0) (x : T.X (U i)) :
    mapRoot d ni (op d ni x) = mainOp d.b i (mapRoot d ni x) :=
  (changeRoot d ni).apply_symm_apply _

theorem criterion (ni : i ≠ 0) (x : T.X (U i)) :
    Thin (T.X (U i)) x ↔ x ∈ ker (op d ni) := by
  obtain ⟨j,ij⟩ := other i ni
  obtain ⟨l,g⟩ := basis _ _ ij
  rw [SectionChart.thin d ni x.property]
  change Thin (d.S.X i) (mapRoot d ni x) ↔ _
  rw [SectionRadical.iff_ker d.G d.regular d.b g d.res,mem_ker,mem_ker,← act]
  exact ⟨fun h => (bijective d ni).1 (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

theorem image (ni : i ≠ 0) : range (op d ni) = ker (op d ni) ∧ finrank k (ker (op d ni)) = 4 := by
  obtain ⟨j,ij⟩ := other i ni
  obtain ⟨l,g⟩ := basis _ _ ij
  obtain ⟨r,e,_⟩ := d.res _ _ _ g
  have t : range (op d ni) = ker (op d ni) := by
    apply SetLike.ext
    intro x
    have q : x ∈ ker (op d ni) ↔ mapRoot d ni x ∈ ker (mainOp d.b i) := by
      rw [mem_ker,mem_ker,← act]
      exact ⟨fun h => by rw [h,map_zero],fun h => (bijective d ni).1 (h.trans (map_zero _).symm)⟩
    rw [q,← e]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(act d ni y).symm⟩
    rintro ⟨y,u⟩
    obtain ⟨z,rfl⟩ := (bijective d ni).2 y
    exact ⟨z,(bijective d ni).1 ((act d ni z).trans u)⟩
  have a := (op d ni).finrank_range_add_finrank_ker
  have b : finrank k (T.X (U i)) = 8 := p.full.2 _ (SectionImage.nz U d.inj ni)
  rw [t,b] at a
  exact ⟨t,by omega⟩

include d in
theorem abelian (ni : i ≠ 0) (x y : T.X (U i)) (hx : Thin (T.X (U i)) x)
    (hy : Thin (T.X (U i)) y) : ⁅(x : L),(y : L)⁆ = 0 := by
  obtain ⟨j,ij⟩ := other i ni
  have u := inside ni x.property
  have v := inside ni y.property
  refine SectionChart.eq d ((alg T U).lie_mem u v) (Submodule.zero_mem _) ?_
  rw [d.image.lie _ u _ v,map_zero]
  have z (a : T.X (U i)) (m : Thin (T.X (U i)) a) : mainOp d.b i (mapRoot d ni a) = 0 := by
    rw [← act,show op d ni a = 0 from (criterion d ni a).mp m,map_zero]
  exact SpecialVector.abelian d.G d.regular d.b d.res ij _ _ (z x hx) (z y hy)

end LieCharTwo.SectionKernel
