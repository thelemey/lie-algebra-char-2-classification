import LieCharTwo.TableShifts

namespace LieCharTwo.TableEdges

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration TableLayers TableShifts

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable (j m : P.even) {D : End k P.E} (hd : D ∈ operators P.form)
  {y : L} (hy : P.rep j D y)

theorem third (n : m ≠ j) : ∃ l : P.even, l.val = m.val+j.val := by
  have a : m.val+j.val ≠ 0 := by
    intro g
    exact n (Subtype.ext (add_right_cancel (g.trans (PencilSwitch.cancel _).symm)))
  exact ⟨⟨_,a,by rw [P.G.add _ P.p.data.torus.1,m.property.2,j.property.2,zero_add]⟩,rfl⟩

theorem sum (d : Data P Q) {j l m : P.even} (h : l.val = m.val+j.val) :
    (d.even l).val = (d.even m).val+(d.even j).val := by
  change d.σ l.val = d.σ m.val+d.σ j.val
  rw [h,map_add]

include e in
theorem ux : diff U (P.high m) (P.low j) ∈ P.top := by
  by_cases n : m = j
  · subst m
    suffices diff U (P.high j) (P.low j) = 0 by rw [this]; exact P.top.zero_mem
    apply TableLayers.zero
    rw [e.high,e.low,smul_lie,lie_smul,smul_inv_smul₀ (pow_ne_zero _ d.nc),
      OddShifts.dual P.G P.p P.h,OddShifts.dual Q.G Q.p Q.h,(torus e).1]
  obtain ⟨l,r⟩ := third j m n
  apply representative e l (P.T.outer j m l r).1
  rw [e.high,e.low,smul_lie,lie_smul,smul_inv_smul₀ (pow_ne_zero _ d.nc),TransportEnd.one]
  exact (Q.T.outer _ _ _ (sum d r)).1

include e hd hy in
theorem uy : diff U (P.high m) y = 0 := by
  apply TableLayers.zero
  rw [e.high,smul_lie]
  by_cases n : m = j
  · subst m
    rw [(P.T.equal _ D hd _ hy).1,(Q.T.equal _ _ (maps d hd) _ (e.rep _ _ _ hy)).1,smul_zero,map_zero]
  obtain ⟨l,r⟩ := third j m n
  rw [((P.T.outer _ _ _ r).2 D hd _ hy).1,((Q.T.outer _ _ _ (sum d r)).2 _ (maps d hd) _ (e.rep _ _ _ hy)).1,
    value,value,TableLayers.trace d hd,map_smul,e.high,smul_comm (d.c^2)]

include e hd hy in
theorem yx : diff U y (P.low m) ∈ P.mid := by
  by_cases n : m = j
  · subst m
    rw [← TableLayers.mid e,TableLayers.eval,e.low,lie_smul]
    exact Q.mid.sub_mem (Q.mid.smul_mem _ (Q.T.equal _ _ (maps d hd) _ (e.rep _ _ _ hy)).2.1)
      ((TableLayers.mid e _).mpr (P.T.equal _ D hd _ hy).2.1)
  obtain ⟨l,r⟩ := third j m n
  apply TableShifts.compare (TableLayers.mid e) ((P.T.outer _ _ _ r).2 D hd _ hy).2
  have t := ((Q.T.outer _ _ _ (sum d r)).2 _ (maps d hd) _ (e.rep _ _ _ hy)).2
  rw [value,value,TableLayers.trace d hd] at t
  rw [e.low,lie_smul,map_smul,e.low,smul_comm _ (d.c^2)⁻¹,← smul_sub]
  exact Q.mid.smul_mem _ t

variable {F : End k P.E} (hf : F ∈ operators P.form) {x : L} (hx : P.rep m F x)

include e hd hy hf hx in
theorem yy : diff U y x ∈ P.top := by
  by_cases n : j = m
  · subst m
    obtain ⟨c,b,a⟩ := (P.T.equal _ D hd _ hy).2.2 F hf _ hx
    obtain ⟨r,t,s⟩ := (Q.T.equal _ _ (maps d hd) _ (e.rep _ _ _ hy)).2.2 _ (maps d hf) _ (e.rep _ _ _ hx)
    rw [TableLayers.trace d hd,TableLayers.trace d hf,← MarkedFour.matrix,a,map_smul,TransportEnd.one] at s
    have z := congrArg (fun A : End k Q.E => Q.form (A Q.f.x) Q.f.y) s
    simp only [LinearMap.smul_apply,one_apply_eq_self,map_smul,Q.f.xy,smul_eq_mul,mul_one] at z
    suffices diff U y x = 0 by rw [this]; exact P.top.zero_mem
    apply TableLayers.zero
    rw [t,b,z,map_smul,(torus e).1]
  obtain ⟨l,r⟩ := third m j n
  apply representative e l (P.T.bracket _ _ _ r D hd _ hy F hf _ hx)
  have t := Q.T.bracket _ _ _ (sum d r) _ (maps d hd) _ (e.rep _ _ _ hy) _ (maps d hf) _ (e.rep _ _ _ hx)
  simp only [value,TableLayers.trace d hd,TableLayers.trace d hf] at t
  rw [MarkedFour.matrix]
  exact t

end LieCharTwo.TableEdges
