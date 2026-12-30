import LieCharTwo.TableBlock
import LieCharTwo.TableSum
import LieCharTwo.TableOrder

namespace LieCharTwo.TableMap

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableMatch TransportEnd

variable (d : Data P Q)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Matches (d : Data P Q) (U : L ≃ₗ[k] R) : Prop where
  tor : ∀ x : P.W 0, U x = (d.tor x : R)
  wt : ∀ a, ∀ x ∈ P.W a, U x ∈ Q.W (d.σ a)
  low : ∀ j, U (P.low j) = (d.c^2)⁻¹ • Q.low (d.even j)
  high : ∀ j, U (P.high j) = d.c^2 • Q.high (d.even j)
  rep : ∀ j D y, P.rep j D y → Q.rep (d.even j) (push d.g D) (U y)
  neg : ∀ a, P.G.χ a P.t = 1 → ∀ x, U (P.V a x) = d.c⁻¹ • Q.V (d.σ a) (d.g x)
  pos : ∀ a, P.G.χ a P.t = 1 → ∀ x, U (P.Z a x) = d.c • Q.Z (d.σ a) (d.g x)

theorem dim (P : MarkedTable k L) : finrank k L = 59 := by
  obtain ⟨co,s,o⟩ := SpecialSizes.sizes P.G P.p.internal P.p.tor P.p.data.torus
  have t := Submodule.finrank_add_eq_of_isCompl co
  rw [← t,s,o]

theorem assemble : ∃ U : L ≃ₗ[k] R, Matches d U := by
  classical
  obtain ⟨D,t⟩ := TableOdd.extend d.tor
  choose B b l h r using TableBlock.block d
  choose C c v z using fun a (ha : P.G.χ a P.t = 1) => TableOdd.block ha d
  let F : I → L →ₗ[k] R := fun a =>
    if e : a ≠ 0 ∧ P.G.χ a P.t = 0 then B ⟨a,e⟩ else if g : P.G.χ a P.t = 1 then C a g else D
  have f₀ : F 0 = D := by simp [F,SpecialSizes.zero P.G P.p.data.torus]
  have fe (j : P.even) : F j.val = B j := by simp [F,j.property.1,j.property.2]
  have fo (a : I) (ha : P.G.χ a P.t = 1) : F a = C a ha := by simp [F,ha]
  have m (a : I) : (P.W a).map (F a) = Q.W (d.σ a) := by
    rcases SpecialSizes.values P.G P.p.data.torus a with e|e
    · by_cases g : a = 0
      · subst a; rw [f₀,map_zero]; exact TableOdd.maps d.tor t
      rw [show F a = _ from fe ⟨a,g,e⟩]
      exact b ⟨a,g,e⟩
    rw [fo a e]; exact c a e
  obtain ⟨U,u⟩ := TableSum.glue P.p.internal Q.p.internal F ((dim P).trans (dim Q).symm) d.σ d.σ.surjective m
  refine ⟨U,fun x => ?_,fun a x hx => ?_,fun j => ?_,fun j => ?_,fun j A y hy => ?_,
    fun a ha x => ?_,fun a ha x => ?_⟩
  · rw [u _ _ x.property,f₀,t]
  · rw [u _ _ hx,← m]; exact ⟨x,hx,rfl⟩
  · rw [u _ _ (FirstClass.low_wt P.G P.p P.q j),fe,l]
  · rw [u _ _ (FirstClass.high_wt P.G P.p P.q j),fe,h]
  · rw [u _ _ hy.wt,fe]; exact r j A y hy
  · rw [u _ _ (vwt P.G P.p P.q ha x),fo a ha,v]
  rw [u _ _ (wt P.G P.p P.q ha x),fo a ha,z]

variable {d} {U : L ≃ₗ[k] R} (e : Matches d U)

include e in
theorem torus : U P.t = Q.t ∧ U P.w = Q.w :=
  ⟨(e.tor ⟨P.t,P.p.data.torus.1⟩).trans d.t,(e.tor ⟨P.w,P.T.label.tor⟩).trans d.w⟩

include e in
theorem action (z : L) (hz : z ∈ P.W 0) : ∀ x, U ⁅z,x⁆ = ⁅U z,U x⁆ := by
  let D := U.toLinearMap.comp (LieAlgebra.ad k L z) - (LieAlgebra.ad k R (U z)).comp U.toLinearMap
  suffices ∀ x, D x = 0 from fun x => sub_eq_zero.mp (this x)
  apply TableSum.test P.p.internal
  intro a x hx
  have w : U z = (d.tor ⟨z,hz⟩ : R) := e.tor ⟨z,hz⟩
  change U ⁅z,x⁆ - ⁅U z,U x⁆ = 0
  rw [P.G.act _ hz _ _ hx,map_smul,w,Q.G.act _ (d.tor ⟨z,hz⟩).property _ _ (e.wt _ _ hx),d.wt,sub_self]

end LieCharTwo.TableMap
