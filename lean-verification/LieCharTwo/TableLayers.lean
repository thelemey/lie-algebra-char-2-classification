import LieCharTwo.TableSpan

namespace LieCharTwo.TableLayers

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TableMap TransportEnd SymplecticSix SpecialSizes Corrections OddFiltration 

variable {d : Data P Q} {U : L ≃ₗ[k] R} (e : Matches d U)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem reflect {A : Submodule k L} {B : Submodule k R}
    (h : ∀ x ∈ A, U x ∈ B) (dim : finrank k A = finrank k B) (x : L) : U x ∈ B ↔ x ∈ A := by
  have g : A.map U.toLinearMap = B := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,hy,rfl⟩; exact h y hy
    rw [← (Submodule.equivMapOfInjective U.toLinearMap U.injective A).finrank_eq,dim]
  refine ⟨fun b => ?_,h x⟩
  rw [← g] at b
  obtain ⟨y,hy,r⟩ := b
  rwa [← U.injective (show U y = U x from r)]

include e in
theorem pos (x : L) : U x ∈ Q.pos ↔ x ∈ P.pos := by
  apply reflect
  · apply TableSpan.pos P U.toLinearMap Q.pos
    intro a ha u
    rw [LinearEquiv.coe_toLinearMap,e.pos _ ha]
    exact Q.pos.smul_mem _ (OddAtlas.mem Q.G Q.p Q.q (d.σ a) (d.g u))
  exact (OddLayers.sizes P.G P.p).1.trans (OddLayers.sizes Q.G Q.p).1.symm

include e in
theorem mid (x : L) : U x ∈ Q.mid ↔ x ∈ P.mid := by
  apply reflect
  · apply TableSpan.mid P U.toLinearMap Q.mid
    · intro x hx
      rw [LinearEquiv.coe_toLinearMap,show U x = _ from e.tor ⟨x,hx⟩]
      exact FourShift.tor Q.G Q.p (d.tor ⟨x,hx⟩).property
    intro j D _ x hx
    exact (e.rep j D x hx).inside
  exact (OddLayers.sizes P.G P.p).2.1.trans (OddLayers.sizes Q.G Q.p).2.1.symm

include e in
theorem top (x : L) : U x ∈ Q.top ↔ x ∈ P.top := by
  apply reflect
  · apply TableSpan.top P U.toLinearMap Q.top
    intro j
    rw [LinearEquiv.coe_toLinearMap,e.high]
    exact Q.top.smul_mem _ (high_mem Q.G Q.p Q.q (d.even j))
  exact (OddLayers.sizes P.G P.p).2.2.trans (OddLayers.sizes Q.G Q.p).2.2.symm

noncomputable def diff (U : L ≃ₗ[k] R) : C2 k L :=
  FilteredIso.pull U - (LieAlgebra.ad k L : C2 k L)

theorem eval (x y : L) : U (diff U x y) = ⁅U x,U y⁆ - U ⁅x,y⁆ := by
  change U (U.symm ⁅U x,U y⁆ - ⁅x,y⁆) = _
  rw [map_sub,U.apply_symm_apply]

theorem zero {x y : L} (h : ⁅U x,U y⁆ = U ⁅x,y⁆) : diff U x y = 0 := by
  apply U.injective
  rw [eval,h,sub_self,map_zero]

theorem alt (x : L) : diff U x x = 0 := zero (by rw [lie_self,lie_self,map_zero])

theorem sym (x y : L) : diff U x y = diff U y x := by
  rw [skew _ (alt (U := U)) y x,TwoCycle.neg (k := k)]

include e in
theorem tor {x : L} (h : x ∈ P.W 0) (y : L) : diff U x y = 0 := zero (TableMap.action e x h y).symm

include e in
theorem representative (j : P.even) {x y : L} {D : End k P.E} (a : P.rep j D ⁅x,y⁆)
    (b : Q.rep (d.even j) (push d.g D) ⁅U x,U y⁆) : diff U x y ∈ P.top := by
  rw [← top e,eval]
  exact GradedRep.unique Q.G Q.p Q.h Q.q (d.even j) b (e.rep _ _ _ a)

theorem trace (d : Data P Q) {D : End k P.E} (h : D ∈ operators P.form) :
    SymplecticFour.tau Q.form Q.f (push d.g D) = SymplecticFour.tau P.form P.f D :=
  MarkedFour.trace P.marked Q.marked P.f Q.f d.g d.iso h

end LieCharTwo.TableLayers
