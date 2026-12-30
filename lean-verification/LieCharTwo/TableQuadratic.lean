import LieCharTwo.TableLayers

namespace LieCharTwo.TableQuadratic

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration TableLayers FilteredIso FirstClass FilteredOrder

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096


variable (h : two (FilteredTorus.flag (laws P.G P.p)) 1 (diff U))

include e h in
theorem relative : diff U ∈ RelativeMaps.binary (P.W 0) (fun x => LieAlgebra.ad k L x) :=
  (FilteredLayers.first P.G P.p (FilteredIso.law U (TableMap.action e)) h).1

include e h in
theorem wt {a b : I} {x y : L} (hx : x ∈ P.W a) (hy : y ∈ P.W b) :
    pull U x y ∈ P.W (a+b) := by
  have g : pull U x y - ⁅x,y⁆ ∈ P.W (a+b) :=
    FirstWeight.bilinear P.G P.p (relative e h) hx hy
  simpa only [sub_add_cancel] using (P.W _).add_mem g (P.G.close _ _ _ hx _ hy)

include e h in
theorem mixed {a : I} (ha : P.G.χ a P.t = 1) {x : L} (hx : x ∈ P.W a) (u : P.E) :
    U ⁅x,P.Z a u⁆ = ⁅U x,U (P.Z a u)⁆ := by
  have z := OddAtlas.wt P.G P.p P.q ha u
  have w := FirstWeight.bilinear P.G P.p (relative e h) hx z
  rw [PencilSwitch.cancel] at w
  have g : TwoCycle.Closed (laws P.G P.p) (P.W 0) (diff U) := by
    obtain ⟨r,o,t⟩ := FilteredLayers.first P.G P.p (FilteredIso.law U (TableMap.action e)) h
    exact ⟨r,o,t⟩
  have xm : x ∈ eig P.t (1 : k) := SpecialSizes.mem.mpr (by rw [P.G.act _ P.p.data.torus.1 _ _ hx,ha])
  have v := TwoEnds.disjoint P.G P.p w (TwoKernel.om P.G P.p g xm (OddAtlas.mem P.G P.p P.q a u))
  have b := TableLayers.eval (U := U) x (P.Z a u)
  rw [v,map_zero] at b
  exact (sub_eq_zero.mp b.symm).symm

include e h in
theorem slot (j : P.even) {a : I} (ha : P.G.χ a P.t = 1) (u : P.E) :
    FirstClass.slot P.G P.p P.q j a (pull U) u =
      (d.c^2)⁻¹ * FirstClass.slot Q.G Q.p Q.q (d.even j) (d.σ a) (LieAlgebra.ad k R) (d.g u) := by
  let x := pull U (P.low j) (P.V a u)
  have w : x ∈ P.W (j.val+a) := wt e h (low_wt P.G P.p P.q j) (vwt P.G P.p P.q ha u)
  have b := OddNeighbors.odd P.G P.p.data j.property.2 ha rfl
  have t := PencilSwitch.same P.G w (OddAtlas.wt P.G P.p P.q b u)
  have tr : Q.G.χ (d.σ j.val) (U ⁅x,P.Z (j.val+a) u⁆) = P.G.χ j.val ⁅x,P.Z (j.val+a) u⁆ := by
    rw [show U ⁅x,P.Z (j.val+a) u⁆ = _ from e.tor ⟨_,t⟩,d.wt]
  have z : U x = ⁅U (P.low j),U (P.V a u)⁆ := U.apply_symm_apply _
  change P.G.χ j.val ⁅x,P.Z (j.val+a) u⁆ = _
  rw [e.low,e.neg _ ha,smul_lie,lie_smul] at z
  rw [← tr,mixed e h b w,z,e.pos _ b,map_add,smul_lie,smul_lie,lie_smul,
    inv_smul_smul₀ d.nc,map_smul] <;> rfl

include e h in
theorem match_form : FirstClass.Q P.G P.p P.q P.j P.l P.w (P.j.val+P.i) (pull U) = P.quad := by
  funext u
  have a := OddNeighbors.odd P.G P.p.data P.j.property.2 P.p.data.torus.2.1 rfl
  have b : d.even P.j = Q.j := Subtype.ext d.sj
  have v : d.even P.l = Q.l := Subtype.ext d.sl
  have z : P.G.χ P.l.val P.w = Q.G.χ Q.l.val Q.w := (d.value P.l.val).symm.trans (by rw [d.sl])
  have g := d.quad u
  change FirstClass.Q Q.G Q.p Q.q Q.j Q.l Q.w (Q.j.val+Q.i) (LieAlgebra.ad k R) (d.g u) = _ at g
  rw [FirstClass.Q,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at g
  rw [FirstClass.Q,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    slot e h P.j a,slot e h P.l a,b,v,map_add,d.sj,d.si,z,
    mul_left_comm (Q.G.χ Q.l.val Q.w)⁻¹ (d.c^2)⁻¹,← mul_add,g,inv_mul_cancel_left₀ (pow_ne_zero _ d.nc)]

end LieCharTwo.TableQuadratic
