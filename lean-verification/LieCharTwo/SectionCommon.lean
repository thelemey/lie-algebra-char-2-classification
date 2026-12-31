import LieCharTwo.SectionCenter
import LieCharTwo.PlaneSum

namespace LieCharTwo.SectionCommon

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)

variable [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L]
  {i : Index n} (a : i ≠ 0) (r : 2 ≤ finrank k (J T i))

include p a r inj in
theorem same : H T U = T.H ∧ finrank k T.H = finrank k (J T i) + 1 := by
  obtain ⟨j,l,nj,nl,c⟩ := (show ∃ j l : I, j ≠ 0 ∧ l ≠ 0 ∧ j ≠ l by decide)
  have x := SectionImage.nz U inj nj
  have y := SectionImage.nz U inj nl
  have w : finrank k (J T (U j)) = finrank k (J T i) := by
    by_cases v : U j = i
    · rw [v]
    exact PlaneIntersection.uniform p x a v
  have g : 2 ≤ finrank k (J T (U j)) := w.symm ▸ r
  constructor
  · apply le_antisymm (tor T U)
    rw [PlaneSum.total p x y (inj.ne c) g]
    exact sup_le (le_iSup (fun b => J T (U b)) j) (le_iSup (fun b => J T (U b)) l)
  exact (PlaneSum.dimensions p x y (inj.ne c) g).1.trans (congrArg (· + 1) w)

include a r inj in
theorem size (g : SectionRows.Large U p) : finrank k (Z U p) = finrank k (J T i) - 2 := by
  have e := SectionCenter.projected U p inj g
  obtain ⟨d,t⟩ := same U p inj a r
  rw [d,t] at e
  omega

include a inj in
theorem two (d : finrank k (J T i) = 2) (g : SectionRows.Large U p) :
    H T U = T.H ∧ finrank k T.H = 3 ∧ finrank k L = 8*2^n-5 ∧
    Z U p = ⊥ ∧ LieAlgebra.center k (alg T U) = ⊥ := by
  obtain ⟨e,m⟩ := same U p inj a d.ge
  rw [d] at m
  have z : Z U p = ⊥ := Submodule.finrank_eq_zero.mp (by rw [size U p inj a d.ge g,d] <;> rfl)
  refine ⟨e,m,?_,z,?_⟩
  · have u := T.dim_full p.full
    have t : 0 < (2:ℕ)^n := pow_pos (by decide) _
    omega
  rw [← SectionCenter.center U p inj]
  apply bot_unique
  intro x hx
  change (x : L) ∈ Z U p at hx
  rw [z,Submodule.mem_bot] at hx
  exact Subtype.ext hx

end LieCharTwo.SectionCommon
