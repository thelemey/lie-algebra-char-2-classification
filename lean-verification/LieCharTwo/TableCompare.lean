import LieCharTwo.TablePairs
import LieCharTwo.TableAction
import LieCharTwo.TableEdges

namespace LieCharTwo.TableCompare

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration TableLayers TableOrder FilteredOrder FilteredTorus

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096


include e in
theorem mm : TableOrder.Pair (diff U) P.pos P.pos ⊥ := by
  intro x hx
  apply TableSpan.pos P (diff U x) ⊥
  intro a ha v
  exact TableSpan.pos P ((diff U).flip (P.Z a v)) ⊥ (fun _ hb u => TablePairs.zz e ha hb u v) x hx

include e in
theorem ou : TableOrder.Pair (diff U) (eig P.t (1 : k)) P.top ⊥ := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro x hx
  apply TableSpan.odd P (diff U x) ⊥ (fun _ hy => TableShifts.um e hx hy)
  intro a ha u
  exact TableSpan.top P ((diff U).flip (P.V a u)) ⊥ (fun j => TableShifts.rise e j ha u) x hx

include e in
theorem yu : TableOrder.Pair (diff U) P.mid P.top ⊥ := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro x hx
  apply TableSpan.mid P (diff U x) ⊥
  · intro y hy
    rw [TableLayers.sym]; exact TableLayers.tor e hy x
  intro j D hd y hy
  exact TableSpan.top P ((diff U).flip y) ⊥ (fun m => TableEdges.uy e j m hd hy) x hx

include e in
theorem ym : TableOrder.Pair (diff U) P.mid P.pos ⊥ := by
  intro x hx
  apply TableSpan.pos P (diff U x) ⊥
  intro a ha u
  exact TableSpan.mid P ((diff U).flip (P.Z a u)) ⊥
    (fun _ h => TableLayers.tor e h _) (fun j _ hd _ hy => TableAction.yz e j hd hy ha u) x hx

include e in
theorem yy : TableOrder.Pair (diff U) P.mid P.mid P.top := by
  intro x hx
  apply TableSpan.mid P (diff U x) P.top
  · intro y hy
    rw [TableLayers.sym,TableLayers.tor e hy]; exact P.top.zero_mem
  intro m F hf y hy
  refine TableSpan.mid P ((diff U).flip y) P.top ?_ ?_ x hx
  · intro z hz
    change diff U z y ∈ P.top
    rw [TableLayers.tor e hz]; exact P.top.zero_mem
  exact fun j _ hd _ h => TableEdges.yy e j m hd h hf hy

include e in
theorem om : TableOrder.Pair (diff U) (eig P.t (1 : k)) P.pos P.top := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro y hy
  apply TableSpan.odd P (diff U y) P.top (widen _ (mm e) bot_le y hy)
  intro a ha u
  rw [TableLayers.sym]
  exact TableSpan.pos P (diff U (P.V a u)) P.top (fun _ hb v => TablePairs.vz e ha hb u v) y hy

include e in
theorem oy : TableOrder.Pair (diff U) (eig P.t (1 : k)) P.mid P.pos := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro x hx
  apply TableSpan.odd P (diff U x) P.pos (widen _ (ym e) bot_le x hx)
  intro a ha u
  refine TableSpan.mid P ((diff U).flip (P.V a u)) P.pos ?_ ?_ x hx
  · intro z hz
    change diff U z _ ∈ P.pos
    rw [TableLayers.tor e hz]; exact P.pos.zero_mem
  exact fun j _ hd _ h => TableAction.yv e j hd h ha u

include e in
theorem oo : TableOrder.Pair (diff U) (eig P.t (1 : k)) (eig P.t (1 : k)) P.mid := by
  have t := widen _ (om e) (laws P.G P.p).uy
  intro x hx
  apply TableSpan.odd P (diff U x) P.mid (t x hx)
  intro b hb v
  refine TableSpan.odd P ((diff U).flip (P.V b v)) P.mid ?_ ?_ x hx
  · intro y hy
    exact TableOrder.swap (diff U) (TableLayers.alt (U := U)) t y hy (P.V b v) (SpecialSizes.mem.mpr (by
      rw [P.G.act _ P.p.data.torus.1 _ _ (vwt P.G P.p P.q hb v),hb]))
  exact fun _ ha u => TablePairs.vv e ha hb u v

include e in
theorem su : TableOrder.Pair (diff U) (eig P.t (0 : k)) P.top P.top := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro y hy
  apply TableSpan.even P (diff U y) P.top (widen _ (TableOrder.swap (diff U) (TableLayers.alt (U := U)) (yu e)) bot_le y hy)
  intro j
  exact TableSpan.top P ((diff U).flip (P.low j)) P.top (fun m => TableEdges.ux e j m) y hy

include e in
theorem sm : TableOrder.Pair (diff U) (eig P.t (0 : k)) P.pos P.pos := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro y hy
  apply TableSpan.even P (diff U y) P.pos (widen _ (TableOrder.swap (diff U) (TableLayers.alt (U := U)) (ym e)) bot_le y hy)
  intro j
  rw [TableLayers.sym]
  exact TableSpan.pos P (diff U (P.low j)) P.pos (fun _ ha u => TableShifts.fall e j ha u) y hy

include e in
theorem sy : TableOrder.Pair (diff U) (eig P.t (0 : k)) P.mid P.mid := by
  apply TableOrder.swap (diff U) (TableLayers.alt (U := U))
  intro y hy
  apply TableSpan.even P (diff U y) P.mid (widen _ (yy e) (laws P.G P.p).uy y hy)
  intro m
  refine TableSpan.mid P ((diff U).flip (P.low m)) P.mid ?_ ?_ y hy
  · intro z hz
    change diff U z _ ∈ P.mid
    rw [TableLayers.tor e hz]; exact P.mid.zero_mem
  exact fun j _ hd _ h => TableEdges.yx e j m hd h

include e in
theorem matched : two (flag (laws P.G P.p)) 1 (diff U) :=
  TableOrder.order (laws P.G P.p) (diff U) TableLayers.alt (sy e) (sm e) (su e)
    (oo e) (oy e) (om e) (ou e) (yy e) (ym e) (yu e) (mm e)
    (TableOrder.swap (diff U) (TableLayers.alt (U := U)) (fun _ hx _ hy => TableShifts.um e hx hy))
    (fun _ hx _ hy => TableShifts.uu e hx hy)

end LieCharTwo.TableCompare
