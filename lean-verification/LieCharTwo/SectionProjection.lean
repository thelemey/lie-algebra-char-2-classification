import LieCharTwo.SectionSelf

namespace LieCharTwo.SectionProjection

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)
  (S : Frame k Q 3) (e : ∀ a : I, S.X a = SectionImage.R T U f a)

noncomputable def coords : L →ₗ[k] (I → k) := LinearMap.pi fun i => p.χ (U i)

include h in
theorem zero_on {x : L} (m : x ∈ H T U) : f x = 0 ↔ coords U p x = 0 := by
  rw [h.kill _ (SectionImage.inside U m)]
  constructor
  · intro l
    have g : x ∈ ⨅ i, ker (p.χ (U i)) := l.2
    rw [Submodule.mem_iInf] at g
    funext i; exact g i
  intro l
  refine ⟨m,?_⟩
  change x ∈ ⨅ a, LinearMap.ker (p.χ (U a))
  rw [Submodule.mem_iInf]
  exact fun i => congrFun l i

omit [CharP k 2] in
theorem image_rank {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k L]
    (M : Submodule k L) (g : L →ₗ[k] V) :
    finrank k (M.map g) + finrank k (ker (g.comp M.subtype)) = finrank k M := by
  have t : range (g.comp M.subtype) = M.map g := by
    ext x; constructor
    · rintro ⟨y,rfl⟩; exact ⟨y,y.property,rfl⟩
    rintro ⟨y,m,rfl⟩; exact ⟨⟨y,m⟩,rfl⟩
  rw [← t]; exact LinearMap.finrank_range_add_finrank_ker _

include h in
theorem rank [FiniteDimensional k L] (M : Submodule k L) (m : M ≤ H T U) :
    finrank k (M.map f) = finrank k (M.map (coords U p)) := by
  have g : ker (f.comp M.subtype) = ker ((coords U p).comp M.subtype) := by
    ext x; exact zero_on U p f h (m x.property)
  have a := image_rank M f
  rw [g] at a
  exact Nat.add_right_cancel (a.trans (image_rank M (coords U p)).symm)

include h e in
theorem brackets {i : I} (ni : i ≠ 0) : J S i = (J T (U i)).map f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,m,y,l,rfl⟩
    rw [e] at m l
    obtain ⟨v,a,rfl⟩ := m
    obtain ⟨w,b,rfl⟩ := l
    exact ⟨_,SectionWeights.mem (sector T U i a) (sector T U i b),
      h.lie _ (part T U i a) _ (part T U i b)⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x,a,y,b,rfl⟩
  rw [← root T U ni] at a b
  change f ⁅x,y⁆ ∈ J S i
  rw [h.lie _ (part T U i a) _ (part T U i b)]
  apply SectionWeights.mem
  · rw [e]; exact ⟨x,a,rfl⟩
  rw [e]; exact ⟨y,b,rfl⟩

include h e in
theorem projected [FiniteDimensional k L] {i : I} (ni : i ≠ 0) :
    finrank k (J S i) = finrank k ((J T (U i)).map (coords U p)) := by
  rw [brackets U p f h S e ni]
  exact rank U p f h _ (le_iSup (fun i => J T (U i)) i)

variable [FiniteDimensional k Q] (q : Data S)

include q in
theorem bounds {i : I} (ni : i ≠ 0) : 0 < finrank k (J S i) ∧ finrank k (J S i) < finrank k S.H := by
  obtain ⟨j,a⟩ := PencilLocal.other i ni
  obtain ⟨x,m,g⟩ := SectionWeights.cross q ni a.2.1 a.2.2
  obtain ⟨y,l,b⟩ := SectionWeights.cross q a.2.1 ni a.2.2.symm
  constructor
  · apply Nat.pos_of_ne_zero
    intro w
    rw [Submodule.finrank_eq_zero.mp w,Submodule.mem_bot] at m
    exact g (by rw [m,map_zero])
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (SectionWeights.sub S i)
    (fun r => b (diag q _ _ (r (SectionWeights.sub S j l))))

end LieCharTwo.SectionProjection
