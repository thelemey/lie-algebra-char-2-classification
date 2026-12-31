import LieCharTwo.SectionGlue

namespace LieCharTwo.SectionSpan

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionIntrinsic SectionGlue

include h in
theorem plane {v : Index n → L} (d : Family p v) (dim : finrank k T.H = 3) :
    finrank k (Submodule.span k (Set.range v)) = 2 := by
  let V := Submodule.span k (Set.range v)
  have a : ∀ i, v i ∈ J T i := by
    intro i
    by_cases z : i = 0
    · rw [z,d.zero]; exact Submodule.zero_mem _
    exact SectionIntrinsic.mem (d.mark i z)
  have b : V ≤ T.H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact SectionWeights.sub T i (a i)
  have c := DirectionRank.rank v p.χ (fun i j => d.sym j i)
    (fun i => diag p i _ (a i)) (fun x m => p.sep x (b m))
  obtain ⟨i,j,ni,_,_⟩ := Note215.axes h
  have n : V ≠ ⊥ := by
    intro t
    have m : v i ∈ V := Submodule.subset_span ⟨i,rfl⟩
    rw [t,Submodule.mem_bot] at m
    exact (d.mark i ni).2.1 m
  have t := Submodule.finrank_mono b
  have z : finrank k V ≠ 0 := mt Submodule.finrank_eq_zero.mp n
  obtain ⟨r,e⟩ := c
  change finrank k V = r + r at e
  change finrank k V = 2
  omega

end LieCharTwo.SectionSpan
