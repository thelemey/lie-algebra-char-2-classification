import LieCharTwo.TableLayers

namespace LieCharTwo.TableShifts

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration TableLayers

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem compare {D : Submodule k L} {H : Submodule k R} (c : ∀ x, U x ∈ H ↔ x ∈ D)
    {x y z : L} (a : ⁅x,y⁆ - z ∈ D) (b : ⁅U x,U y⁆ - U z ∈ H) : diff U x y ∈ D := by
  have r := H.sub_mem b ((c _).mpr a)
  rw [map_sub,sub_sub_sub_cancel_right] at r
  rwa [← c,TableLayers.eval]

theorem value (d : Data P Q) (j : P.even) : Q.G.χ (d.even j).val Q.w = P.G.χ j.val P.w :=
  d.value _

theorem scalar (d : Data P Q) : d.c^2 * d.c⁻¹ = d.c := by
  rw [sq,mul_assoc,mul_inv_cancel₀ d.nc,mul_one]

theorem inverse (d : Data P Q) : (d.c^2)⁻¹ * d.c = d.c⁻¹ := by
  rw [sq,mul_inv_rev,mul_assoc,inv_mul_cancel₀ d.nc,mul_one]

theorem maps (d : Data P Q) {D : End k P.E} (h : D ∈ operators P.form) :
    push d.g D ∈ operators Q.form := TransportEnd.alternates d.g P.form Q.form d.iso D h

include e in
theorem rise (j : P.even) {a : I} (ha : P.G.χ a P.t = 1) (u : P.E) :
    diff U (P.high j) (P.V a u) = 0 := by
  apply TableLayers.zero
  have b := OddNeighbors.odd P.G P.p.data j.property.2 ha rfl
  rw [up P.G P.p P.q j ha,e.pos _ b,e.high,e.neg _ ha,smul_lie,lie_smul,smul_smul,scalar,
    up Q.G Q.p Q.q _ (d.odd ha),map_add] <;> rfl

include e in
theorem fall (j : P.even) {a : I} (ha : P.G.χ a P.t = 1) (u : P.E) :
    diff U (P.low j) (P.Z a u) ∈ P.pos := by
  have b := OddNeighbors.odd P.G P.p.data j.property.2 ha rfl
  apply compare (TableLayers.pos e) (down P.G P.p P.h P.q j ha u)
  rw [e.low,e.pos _ ha,e.neg _ b,smul_lie,lie_smul,smul_smul,inverse,map_add,← smul_sub]
  exact Q.pos.smul_mem _ (down Q.G Q.p Q.h Q.q (d.even j) (d.odd ha) (d.g u))

include e in
theorem uu {x y : L} (hx : x ∈ P.top) (hy : y ∈ P.top) : diff U x y = 0 := by
  apply TableLayers.zero
  have a : ⁅x,y⁆ = 0 := (laws P.G P.p).uu _ hx _ hy
  have b : ⁅U x,U y⁆ = 0 := (laws Q.G Q.p).uu _ ((TableLayers.top e _).mpr hx) _ ((TableLayers.top e _).mpr hy)
  rw [a,b,map_zero]

include e in
theorem um {x y : L} (hx : x ∈ P.top) (hy : y ∈ P.pos) : diff U x y = 0 := by
  apply TableLayers.zero
  have a : ⁅x,y⁆ = 0 := (laws P.G P.p).um _ hx _ hy
  have b : ⁅U x,U y⁆ = 0 := (laws Q.G Q.p).um _ ((TableLayers.top e _).mpr hx) _ ((TableLayers.pos e _).mpr hy)
  rw [a,b,map_zero]

end LieCharTwo.TableShifts
