import LieCharTwo.OddRigid

namespace LieCharTwo.OddLine

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} (p : Data G i N d t)
  (s : finrank k (range (N i)) = 4) (nj : j ≠ 0) (hj : G.χ j t = 0) (ha : G.χ a t = 1)


structure Mark (G : Grading W) (i j : I) (N : ∀ j, End k (W j)) (t : L) (x y : W j) : Prop where
  nonzero : j ≠ 0
  even : G.χ j t = 0
  dual : form W G.χ j i (N j x) y = 1
  zero : G.sqr (N j x) = 0
  unit : G.sqr (N j y) ≠ 0
  move : ∀ {a b : I}, G.χ a t = 1 → ∀ e : j+a = b,
    range (SpecialRanks.mul G e (N j x)) = range (N b) ∧ ker (SpecialRanks.mul G e (N j x)) = range (N a)

variable {x y : W j} (m : Mark G i j N t x y)

omit [FiniteDimensional k L] [CharP k 2] in
include m in
theorem nonzero : N j x ≠ 0 := by
  intro h
  have e := m.dual
  rw [h,map_zero,LinearMap.zero_apply] at e
  exact zero_ne_one e

include p m in
theorem evaluate (w : W j) : ⁅(N j x : L),(w : L)⁆ = form W G.χ j i (N j x) w • t :=
  (row G p m.nonzero m.even _ (p.nil _ _)).1 w

include p m in
theorem dual : ⁅(N j x : L),(y : L)⁆ = t := by rw [evaluate G p m,m.dual,one_smul]

include p m in
theorem singular (w : W j) : G.sqr (N j w) = 0 ↔ N j w ∈ k ∙ N j x := by
  constructor
  · intro h
    have g := SpinPair.formula _ _ (alt G p m.nonzero m.even) (even G p m.nonzero m.even).2 m.dual w
    rw [g,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,G.pol,G.scale,G.scale,
      m.zero,smul_zero,add_zero,smul_lie,lie_smul,abelian G p m.nonzero m.even,smul_zero,smul_zero,add_zero] at h
    have a := (smul_eq_zero.mp h).resolve_right m.unit
    rw [g,eq_zero_of_pow_eq_zero a,zero_smul,zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  intro h
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
  rw [← e,Submodule.coe_smul_of_tower,G.scale,m.zero,smul_zero]

include p m in
theorem normalized [IsAlgClosed k] : ∃ r ∈ range (N j), G.sqr r = t := by
  have h := (row G p m.nonzero m.even _ (p.nil j y)).2
  have nz : G.χ i (G.sqr (N j y)) ≠ 0 := fun u => m.unit (h.trans (by rw [u,zero_smul]))
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G.χ i (G.sqr (N j y)))⁻¹ (by decide : 0 < 2)
  refine ⟨c • N j y,(range _).smul_mem _ (mem_range_self _ _),?_⟩
  rw [Submodule.coe_smul_of_tower,G.scale,h,hc,smul_smul,inv_mul_cancel₀ nz,one_smul]

omit [CharP k 2] [FiniteDimensional k L] in
include m ha in
theorem shift (e : j+a = b) : Nonempty (((W a) ⧸ range (N a)) ≃ₗ[k] range (N b)) := by
  rw [← (m.move ha e).1,← (m.move ha e).2]
  exact ⟨LinearMap.quotKerEquivRange _⟩

omit [CharP k 2] [FiniteDimensional k L] in
include m ha in
theorem iff_zero {v : W a} : ⁅(N j x : L),(v : L)⁆ = 0 ↔ v ∈ range (N a) := by
  rw [← (m.move ha rfl).2,mem_ker]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

omit [CharP k 2] [FiniteDimensional k L] in
include m ha in
theorem onto (e : j+a = b) (v : W b) (hv : v ∈ range (N b)) : ∃ w : W a, ⁅(N j x : L),(w : L)⁆ = (v : L) := by
  rw [← (m.move ha e).1] at hv
  obtain ⟨w,hw⟩ := hv
  exact ⟨w,congrArg Subtype.val hw⟩

include p s nj hj in
theorem mark [IsAlgClosed k] (u : Compatible G N) : ∃ x y, Mark G i j N t x y := by
  obtain ⟨x,y,h,z⟩ := OddNeighbors.choose G p nj hj
  have g := OddRigid.action G p s nj hj p.torus.2.1 u (rfl : j+i = j+i) h z
  refine ⟨x,y,nj,hj,h,z,g.2.2,?_⟩
  intro a b ha e
  have r := OddRigid.action G p s nj hj ha u e h z
  exact ⟨r.1,r.2.1⟩

end LieCharTwo.OddLine
