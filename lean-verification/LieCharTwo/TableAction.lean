import LieCharTwo.TableShifts

namespace LieCharTwo.TableAction

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration TableLayers TableShifts

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096


variable (j : P.even) {D : End k P.E} (hd : D ∈ operators P.form)
  {y : L} (hy : P.rep j D y) {a : I} (ha : P.G.χ a P.t = 1) (u : P.E)

include e hd hy ha in
theorem yz : diff U y (P.Z a u) = 0 := by
  apply TableLayers.zero
  have b := OddNeighbors.odd P.G P.p.data j.property.2 ha rfl
  have t := (Q.T.odd (d.even j) _ (maps d hd) _ (e.rep _ _ _ hy) _ (d.odd ha) (d.g u)).1
  rw [value,d.value,TableLayers.trace d hd,TransportEnd.act] at t
  rw [e.pos _ ha,lie_smul,t,(P.T.odd _ D hd _ hy _ ha u).1,e.pos _ b]
  simp only [map_add,map_smul] <;> rfl

include e hd hy ha in
theorem yv : diff U y (P.V a u) ∈ P.pos := by
  have b := OddNeighbors.odd P.G P.p.data j.property.2 ha rfl
  have t := (Q.T.odd (d.even j) _ (maps d hd) _ (e.rep _ _ _ hy) _ (d.odd ha) (d.g u)).2
  have v : Q.G.χ ((d.even j).val + d.σ a) Q.w = P.G.χ (j.val+a) P.w := by
    rw [← d.value (j.val+a),map_add] <;> rfl
  rw [v,value,TableLayers.trace d hd,TransportEnd.act] at t
  apply TableShifts.compare (TableLayers.pos e) (P.T.odd _ D hd _ hy _ ha u).2
  rw [e.neg _ ha,lie_smul,e.neg _ b,map_add,map_add,map_smul,← smul_sub]
  exact Q.pos.smul_mem _ t

end LieCharTwo.TableAction
