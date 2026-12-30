import LieCharTwo.TableShifts

namespace LieCharTwo.TablePairs

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration TableLayers TableShifts

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096


variable {a b : I} (ha : P.G.χ a P.t = 1) (hb : P.G.χ b P.t = 1) (u v : P.E)

include e ha hb in
theorem zz : diff U (P.Z b u) (P.Z a v) = 0 := by
  apply TableLayers.zero
  rw [e.pos _ hb,e.pos _ ha,smul_lie,lie_smul,smul_smul,← sq]
  by_cases n : a = b
  · subst b
    rw [GradedForm.same P.G P.p (OddAtlas.mem P.G P.p P.q a u) (OddAtlas.mem P.G P.p P.q a v)
        (OddAtlas.wt P.G P.p P.q ha u) (OddAtlas.wt P.G P.p P.q ha v),
      GradedForm.same Q.G Q.p (OddAtlas.mem Q.G Q.p Q.q _ _) (OddAtlas.mem Q.G Q.p Q.q _ _)
        (OddAtlas.wt Q.G Q.p Q.q (d.odd ha) (d.g u)) (OddAtlas.wt Q.G Q.p Q.q (d.odd ha) (d.g v)),
      smul_zero,map_zero]
  obtain ⟨j,rfl⟩ := FourValues.index P.G P.p ha hb n
  rw [map_add,(P.T.pairs a ha j u v).1,
    (Q.T.pairs _ (d.odd ha) (d.even j) (d.g u) (d.g v)).1,
    value,d.iso,map_smul,e.high,smul_comm (d.c^2)]

include e ha hb in
theorem vv : diff U (P.V a u) (P.V b v) ∈ P.mid := by
  by_cases n : a = b
  · subst b
    rw [← TableLayers.mid e,TableLayers.eval]
    exact Q.mid.sub_mem (FourShift.tor Q.G Q.p (PencilSwitch.same Q.G
      (e.wt _ _ (vwt P.G P.p P.q ha u)) (e.wt _ _ (vwt P.G P.p P.q ha v))))
      ((TableLayers.mid e _).mpr (FourShift.tor P.G P.p (PencilSwitch.same P.G
        (vwt P.G P.p P.q ha u) (vwt P.G P.p P.q ha v))))
  obtain ⟨j,rfl⟩ := FourValues.index P.G P.p ha hb n
  apply TableShifts.compare (TableLayers.mid e) (P.T.pairs a ha j u v).2.1
  have g := (Q.T.pairs _ (d.odd ha) (d.even j) (d.g u) (d.g v)).2.1
  rw [value,d.iso] at g
  rw [e.neg _ ha,e.neg _ hb,map_smul,e.low,map_add,smul_lie,lie_smul,smul_smul,← sq,inv_pow,
    smul_comm (P.G.χ j.val P.w * P.form u v),← smul_sub]
  exact Q.mid.smul_mem _ g

include e ha hb in
theorem vz : diff U (P.V a u) (P.Z b v) ∈ P.top := by
  by_cases n : a = b
  · subst b
    suffices diff U (P.V a u) (P.Z a v) = 0 by rw [this]; exact P.top.zero_mem
    apply TableLayers.zero
    rw [e.neg _ ha,e.pos _ ha,smul_lie,lie_smul,inv_smul_smul₀ d.nc,
      P.T.at_zero _ ha,Q.T.at_zero _ (d.odd ha),map_smul,map_add,map_smul,
      (torus e).1,(torus e).2,d.iso,d.value]
  obtain ⟨j,rfl⟩ := FourValues.index P.G P.p ha hb n
  apply representative e j (P.T.pairs a ha j u v).2.2
  have g : push d.g (SymplecticFour.phi P.form u v) =
      SymplecticFour.phi Q.form (d.g u) (d.g v) := TransportEnd.wedge d.g P.form Q.form d.iso u v
  have t := (Q.T.pairs _ (d.odd ha) (d.even j) (d.g u) (d.g v)).2.2
  rw [value,d.value,d.iso] at t
  rw [e.neg _ ha,e.pos _ hb,smul_lie,lie_smul,inv_smul_smul₀ d.nc,
    map_add,map_add,map_smul,map_smul,g,TransportEnd.one]
  exact t

end LieCharTwo.TablePairs
