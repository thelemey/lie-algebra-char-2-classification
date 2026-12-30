import LieCharTwo.TableCompare
import LieCharTwo.TableQuadratic

namespace LieCharTwo.Note213

open Module FanoDirections PencilSwitch OddNeighbors OddProducts

variable {k L R : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Rigidity at every common marked parameter. The resulting equivalence also
matches the prescribed torus map, including the two distinguished vectors. -/
theorem rigidity (gen : product (⊤ : Submodule k L) ⊤ = ⊤) (d : TableMatch.Data P Q) :
    ∃ V : L ≃ₗ⁅k⁆ R, (∀ x : P.W 0, V x = (d.tor x : R)) ∧ V P.t = Q.t ∧ V P.w = Q.w := by
  obtain ⟨U,e⟩ := TableMap.assemble d
  have b := TableCompare.matched e
  have a := OddNeighbors.odd P.G P.p.data P.j.property.2 P.p.data.torus.2.1 rfl
  obtain ⟨V,v,r⟩ := FilteredIso.match_laws P.G P.p P.h P.q P.j a P.l P.T
    (OddRelations.odd_square P.G P.p gen) P.ne U (TableMap.action e) b (TableQuadratic.match_form e b)
  let F : L ≃ₗ⁅k⁆ R := { V with map_lie' := by intros; apply r }
  exact ⟨F,fun x => (v _ x.property).trans (e.tor x),
    (v _ P.p.data.torus.1).trans (TableMap.torus e).1,
    (v _ P.T.label.tor).trans (TableMap.torus e).2⟩

theorem note (gen : product (⊤ : Submodule k L) ⊤ = ⊤) (z : P.z = Q.z) :
    ∃ V : L ≃ₗ⁅k⁆ R, V P.t = Q.t ∧ V P.w = Q.w := by
  obtain ⟨d⟩ := TableMatch.make z
  obtain ⟨V,_,h⟩ := rigidity gen d
  exact ⟨V,h⟩

end LieCharTwo.Note213
