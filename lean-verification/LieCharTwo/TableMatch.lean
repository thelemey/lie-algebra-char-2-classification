import LieCharTwo.MarkedTable

namespace LieCharTwo.TableMatch

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

/-- Matched toral, symplectic and scalar data. -/
structure Data (P : MarkedTable k L) (Q : MarkedTable k R) where
  σ : I ≃ₗ[ZMod 2] I
  si : σ P.i = Q.i
  sj : σ P.j.val = Q.j.val
  sl : σ P.l.val = Q.l.val
  tor : P.W 0 ≃ₗ[k] Q.W 0
  wt : ∀ a, ∀ x : P.W 0, Q.G.χ (σ a) (tor x) = P.G.χ a x
  t : (tor ⟨P.t,P.p.data.torus.1⟩ : R) = Q.t
  w : (tor ⟨P.w,P.T.label.tor⟩ : R) = Q.w
  g : P.E ≃ₗ[k] Q.E
  iso : ∀ x y, Q.form (g x) (g y) = P.form x y
  c : k
  nc : c ≠ 0
  quad : ∀ x, Q.quad (g x) = c^2 * P.quad x

set_option maxHeartbeats 1500000

theorem make [IsAlgClosed k] (e : P.z = Q.z) : Nonempty (Data P Q) := by
  obtain ⟨σ,si,sj,sl⟩ := TableLabels.match_labels P.free Q.free
  obtain ⟨u,hu⟩ := P.chart
  obtain ⟨v,hv⟩ := Q.chart
  let T := u.trans v.symm
  have t (x : P.W 0) : v (T x) = u x := v.apply_symm_apply _
  obtain ⟨g,c,n,s,r⟩ := MarkedFour.align P.marked Q.marked
  refine ⟨⟨σ,si,sj,sl,T,?_,?_,?_,g,s,c,n,r⟩⟩
  · intro a x
    have d := t x
    rw [hu,hv,Prod.mk.injEq,Prod.mk.injEq] at d
    have f := PencilPlanes.extend P.free (fun b => Q.G.χ (σ b) (T x)) (fun b => P.G.χ b x)
      (fun b l => by rw [map_add,Q.G.add _ (T x).property]) (P.G.add _ x.property)
      (by rw [si,d.1]) (by rw [sj,d.2.1]) (by rw [sl,d.2.2])
    exact congrFun f a
  · refine congrArg Subtype.val (show T ⟨P.t,P.p.data.torus.1⟩ = ⟨Q.t,Q.p.data.torus.1⟩ from ?_)
    apply v.injective
    rw [t,hu,hv]
    simp only [P.p.data.torus.2.1,Q.p.data.torus.2.1,P.j.property.2,Q.j.property.2,P.l.property.2,Q.l.property.2]
  · refine congrArg Subtype.val (show T ⟨P.w,P.T.label.tor⟩ = ⟨Q.w,Q.T.label.tor⟩ from ?_)
    apply v.injective
    rw [t,hu,hv]
    simp only [P.T.label.zero,P.T.label.unit,Q.T.label.zero,Q.T.label.unit]
    exact congrArg (fun z => ((0 : k),(1 : k),z)) e

variable (d : Data P Q)

theorem Data.parity (a : I) : Q.G.χ (d.σ a) Q.t = P.G.χ a P.t := by
  rw [← d.t]; exact d.wt a ⟨_,P.p.data.torus.1⟩

theorem Data.value (a : I) : Q.G.χ (d.σ a) Q.w = P.G.χ a P.w := by
  rw [← d.w]; exact d.wt a ⟨_,P.T.label.tor⟩

abbrev Data.even (j : P.even) : Q.even :=
  ⟨d.σ j.val,fun h => j.property.1 (d.σ.injective (h.trans (map_zero d.σ).symm)),(d.parity _).trans j.property.2⟩

theorem Data.odd {a : I} (h : P.G.χ a P.t = 1) : Q.G.χ (d.σ a) Q.t = 1 := (d.parity a).trans h

end LieCharTwo.TableMatch
