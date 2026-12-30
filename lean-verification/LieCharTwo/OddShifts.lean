import LieCharTwo.OddAtlas

namespace LieCharTwo.OddShifts

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

variable (q : Atlas G p X) (j : J G t) (ha : G.χ a t = 1)

noncomputable def high := q.c j • (r j.val : L)
noncomputable def low := (q.c j)⁻¹ • (X j : L)
noncomputable def V (a : I) := (LieAlgebra.ad k L (X q.o)).comp (Z G p q (q.o.val+a))

theorem high_mem : high G p q j ∈ U₂ := Submodule.smul_mem _ _ (pos G j)

theorem low_mem : low G p q j ∈ S := Submodule.smul_mem _ _ (OddMoves.neg G p j X)

include ha in
theorem vwt (u : range (N i)) : V G p q a u ∈ W a := by
  have b := odd G p.data q.o.property.2 ha rfl
  have t := G.close _ _ _ (X q.o).property _ (wt G p q b u)
  rwa [← add_assoc,PencilSwitch.cancel,zero_add] at t

include h in
theorem dual : ⁅high G p q j,low G p q j⁆ = t := by
  rw [high,low,smul_lie,lie_smul,h,smul_smul,mul_inv_cancel₀ (q.nz j),one_smul]

include h in
theorem test (hx : x ∈ O) : ⁅high G p q j,x⁆ = 0 ↔ x ∈ M₁ := by
  refine ⟨?_,fun a => um G p _ (high_mem G p q j) _ a⟩
  intro e
  have a := leibniz_lie (high G p q j) (low G p q j) x
  rw [e,lie_zero,add_zero,dual G p h,OddMoves.act hx] at a
  rw [← a]
  exact uo G p _ (high_mem G p q j) _ (so _ (low_mem G p q j) _ hx)

include ha in
theorem up (u : range (N i)) : ⁅high G p q j,V G p q a u⁆ = Z G p q (j.val+a) u := by
  have b : G.χ (q.o.val+a+i) t = 0 := by
    rw [G.add _ p.data.torus.1,odd G p.data q.o.property.2 ha rfl,p.data.torus.2.1,PencilElimination.twice (k := k)]
  have g := q.trans j _ b
  rw [add_assoc j.val,← add_assoc q.o.val,← add_assoc q.o.val,PencilSwitch.cancel,zero_add,← add_assoc] at g
  rw [high,smul_lie]
  exact congrArg (fun A : End k M₁ => (A (embed G p u) : L)) g

include h ha in
theorem down (u : range (N i)) : ⁅low G p q j,Z G p q a u⁆ - V G p q (j.val+a) u ∈ M₁ := by
  have b := odd G p.data j.property.2 ha rfl
  have z := OddAtlas.mem G p q a u
  have g : V G p q (j.val+a) u ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q b u),b])
  apply (test G p h q j (Submodule.sub_mem _ (so _ (low_mem G p q j) _ ((OddLayers.sub G p).2.2 z)) g)).mp
  rw [lie_sub,up G p q j b,← add_assoc,PencilSwitch.cancel,zero_add,leibniz_lie,dual G p h,
    OddMoves.act ((OddLayers.sub G p).2.2 z),(test G p h q j ((OddLayers.sub G p).2.2 z)).mpr z,
    lie_zero,add_zero,sub_self]

include h ha in
theorem coordinates (hx : x ∈ W a) : ∃! u, x - V G p q a u ∈ M₁ := by
  let j := q.o
  have g : x ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ hx,ha])
  have b := odd G p.data j.property.2 ha rfl
  have e : ⁅high G p q j,x⁆ ∈ range (Z G p q (j.val+a)) := by
    rw [OddAtlas.onto G p q b]
    exact ⟨uo G p _ (high_mem G p q j) _ g,G.close _ _ _ (Submodule.smul_mem (W j.val) _ (r j.val).property) _ hx⟩
  obtain ⟨u,hu⟩ := e
  have crit (v : range (N i)) : x - V G p q a v ∈ M₁ ↔ u = v := by
    have z : V G p q a v ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q ha v),ha])
    rw [← test G p h q j (Submodule.sub_mem _ g z),lie_sub,up G p q j ha,sub_eq_zero,← hu,(inj G p q _).eq_iff]
  exact ⟨u,(crit u).mpr rfl,fun v hv => ((crit v).mp hv).symm⟩

end LieCharTwo.OddShifts
