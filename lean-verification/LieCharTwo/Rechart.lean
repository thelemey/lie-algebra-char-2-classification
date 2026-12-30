import LieCharTwo.SpecialPoint

namespace LieCharTwo.Rechart

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilTwist PencilElimination
  PencilPropagation PencilLocal SpecialShift SpecialGrading SpecialPencil 

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

set_option maxHeartbeats 1000000

variable (v : W i) (res : Note208.Result G h p) (hi : i ≠ 0) (b : Coeff G v)
  (z : mainOp p i v = 0)

include z in
theorem transport (x : W j) : op h p s v res hi b j (iso b s j x) = iso b s j (mainOp p j x) := by
  apply Subtype.ext
  change SpecialDerivation.delta h p s v (iso b s j x) = _
  rw [image,SpecialDerivation.formula h p s v res hi b x.property,Note207.value,z,
    Submodule.coe_zero,zero_lie,lie_zero,smul_zero,add_zero,image]

include z in
theorem rank (n : j ≠ 0) : finrank k (LinearMap.range (op h p s v res hi b j)) = 4 := by
  obtain ⟨a,t⟩ := PencilLocal.other _ n
  obtain ⟨c,g⟩ := PencilPropagation.basis _ _ t
  exact (SpecialSection.conjugate _ _ (iso b s j) (transport h p s v res hi b z)).trans (res _ _ _ g).1

include z in
theorem square (n : j ≠ 0) (x : spaces b s j) :
    op h p s v res hi b j (op h p s v res hi b j x) = 0 := by
  obtain ⟨a,t⟩ := PencilLocal.other _ n
  obtain ⟨c,g⟩ := PencilPropagation.basis _ _ t
  have u (y : W j) : mainOp p j (mainOp p j y) = 0 :=
    LinearMap.mem_ker.mp (by rw [← (res _ _ _ g).2.1]; exact LinearMap.mem_range_self _ _)
  obtain ⟨y,rfl⟩ := (iso b s j).surjective x
  rw [transport h p s v res hi b z,transport h p s v res hi b z,u,map_zero]

variable (nz : ∀ a d, PencilLabels.Free i a d → label h p v b a d ≠ 0)

include z nz res hi in
theorem regular : Regular (move b s) := by
  intro j l jl
  by_cases a : i = j
  · subst j; exact (SpecialGrading.regular b s h jl).1
  by_cases d : i = l
  · subst l; exact (SpecialGrading.regular b s h (PencilTwist.flip jl)).2
  have ij : Pair i j := ⟨hi,jl.1,a⟩
  have nd := (SpecialGrading.regular b s h ij).2
  by_cases e : i+j = l
  · subst l
    rw [add_comm]
    have eq : form (spaces b s) (move b s).χ j (j+i) = form (spaces b s) (move b s).χ j i :=
      LinearMap.ext fun x => LinearMap.ext fun y => SpecialRanks.along (move b s) x y
    rwa [eq]
  have g : PencilLabels.Free i j l := ⟨hi,jl.1,jl.2.1,a,jl.2.2,d,e⟩
  have left (x : spaces b s j) (u : ∀ y, form (spaces b s) (move b s).χ j l x y = 0) : x = 0 := by
    have t : label h p v b j l • x + (p.β i j ^ 2)⁻¹ • op h p s v res hi b j x = 0 := by
      apply nd.1
      intro y
      rw [map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
        smul_eq_mul,smul_eq_mul,← SpecialPencil.pencil h p s v res hi b g,u]
    have q := congrArg (op h p s v res hi b j) t
    rw [map_add,map_smul,map_smul,square h p s v res hi b z jl.1,smul_zero,add_zero,map_zero] at q
    rw [(smul_eq_zero.mp q).resolve_left (nz _ _ g),smul_zero,add_zero] at t
    exact (smul_eq_zero.mp t).resolve_left (nz _ _ g)
  refine ⟨left,fun x u => left x fun y => ?_⟩
  change (move b s).χ l ⁅(x : L),(y : L)⁆ = 0
  rw [← lie_skew,map_neg,PencilTable.minus]
  exact u y

end LieCharTwo.Rechart
