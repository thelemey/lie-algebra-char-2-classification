import LieCharTwo.CentralLocal

namespace LieCharTwo.CentralRank

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

theorem pencil (g : PencilLabels.Free i j l) (x y : W i) :
    form W G.χ i l x y = p.β i l / p.β i j * form W G.χ i j x y +
      (p.β i j ^ 2)⁻¹ * form W G.χ i j (mainOp p i x) y := by
  have t := PencilNormal.read p (first g) l x y
  rw [PencilZero.unique G h p g] at t
  change form W G.χ i j (mainOp p i x) y = p.β i j ^ 2 * form W G.χ i l x y +
    p.β i j * p.β i l * form W G.χ i j x y at t
  have ha := p.nz _ _ (first g)
  rw [t,mul_add,inv_mul_cancel_left₀ (pow_ne_zero _ ha),add_left_comm]
  have a : (p.β i j ^ 2)⁻¹ * (p.β i j * p.β i l * form W G.χ i j x y) =
      p.β i l / p.β i j * form W G.χ i j x y := by field_simp
  rw [a,twice (k := k),add_zero]

include s in
theorem test (g : PencilLabels.Free i j l) (nz : mainOp p i ≠ 0) : CentralTest.Test G h p i j l := by
  have ad := (PencilIsotropic.paired p (first g)).adj
  rw [axis_eq p g,PencilZero.unique G h p g] at ad
  have sq := note207 G h p g
  rw [PencilZero.unique G h p g] at sq
  exact CentralLocal.all G g s (h _ _ (first g)) (h _ _ (PencilTwist.flip (first g)))
    (h _ _ (plus (first g))) _ (fun a => DFunLike.congr_fun sq a) ad _ _
    (inv_ne_zero (pow_ne_zero _ (p.nz _ _ (first g)))) (pencil G h p g) nz

include s in
theorem rank (hi : i ≠ 0) (nz : mainOp p i ≠ 0) :
    finrank k (LinearMap.range (mainOp p i)) = 4 ∧ LinearMap.range (mainOp p i) = LinearMap.ker (mainOp p i) := by
  obtain ⟨j,ij⟩ := other _ hi
  obtain ⟨l,g⟩ := basis _ _ ij
  have a := test G h p s g nz
  exact ⟨CentralTest.rank G h p g (fun x hx _ => a x hx),CentralTest.image_eq G h p g a⟩

include s in
theorem direction (g : PencilLabels.Free i j l) (nz : mainOp p i ≠ 0) :
    ∃ H ∈ W 0, G.χ i H = 0 ∧ G.χ j H = 1 ∧ G.χ l H = p.β i l / p.β i j ∧
      ∀ x : W i, mainOp p i x = 0 →
        (∀ y : W i, ⁅(x : L),(y : L)⁆ = form W G.χ i j x y • H) ∧
        G.sqr x = (table G h).q i j x • G.sqr H := by
  obtain ⟨v,hv⟩ : ∃ v, mainOp p i v ≠ 0 := by
    by_contra! h
    exact nz (LinearMap.ext h)
  let w := mainOp p i v
  have hw : mainOp p i w = 0 := by
    have e := note207 G h p g
    rw [PencilZero.unique G h p g] at e
    exact DFunLike.congr_fun e v
  obtain ⟨z,hz⟩ := CentralWitness.dual _ (h _ _ (first g)) w hv
  let H := ⁅(w : L),(z : L)⁆
  have t := same G w.property z.property
  have a : G.χ i H = 0 := diag G w.property z.property
  have b : G.χ j H = 1 := hz
  have c : G.χ l H = p.β i l / p.β i j := (CentralTest.pencil G h p g w z hw).trans (by rw [hz,mul_one])
  refine ⟨H,t,a,b,c,fun x hx => ⟨fun y => ?_,?_⟩⟩
  · apply CentralLocal.sep G g (same G x.property y.property) ((W 0).smul_mem _ t)
    · rw [map_smul,a,smul_zero,diag G x.property y.property]
    · rw [map_smul,b,smul_eq_mul,mul_one]; rfl
    rw [map_smul,c,smul_eq_mul,mul_comm]
    exact CentralTest.pencil G h p g x y hx
  apply CentralLocal.sep G g (G.tor _ _ x.property) ((W 0).smul_mem _ (G.tor _ _ t))
  · rw [map_smul,tor_square G t (first g).1,a,zero_pow (by decide : 2 ≠ 0),smul_zero]
    exact self G x.property
  · rw [map_smul,tor_square G t (first g).2.1,b,one_pow,smul_eq_mul,mul_one]; rfl
  rw [map_smul,tor_square G t (first (permute _ _ _ g).1).2.1,c,smul_eq_mul,mul_comm]
  exact test G h p s g nz x hx

omit [IsAlgClosed k] [FiniteDimensional k L] in
include s in
theorem internal (v : L) (t : k) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0) : DirectSum.IsInternal (spaces W v t z) := by
  let e := Submodule.orderIsoMapComap (slide v t z)
  obtain ⟨a,b⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  refine ⟨iSupIndep.map_orderIso e a,?_⟩
  change (⨆ i, e (W i)) = ⊤
  rw [← e.map_iSup,b,e.map_top]

end LieCharTwo.CentralRank
