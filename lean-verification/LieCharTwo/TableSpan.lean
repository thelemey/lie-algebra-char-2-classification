import LieCharTwo.TableMap

namespace LieCharTwo.TableSpan

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable SymplecticSix

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  (P : MarkedTable k L)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {V : Type*} [AddCommGroup V] [Module k V] (f : L →ₗ[k] V) (D : Submodule k V)

theorem top (h : ∀ j, f (P.high j) ∈ D) : ∀ x ∈ P.top, f x ∈ D := by
  suffices P.top ≤ D.comap f from fun x hx => this hx
  apply WeightBlocks.all
  intro a ha x hx
  obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp hx
  change f (x : L) ∈ D
  rw [← e,Submodule.coe_smul_of_tower,map_smul]
  apply D.smul_mem
  by_cases z : a = 0
  · subst a; rw [P.p.zero,Submodule.coe_zero,map_zero]; exact D.zero_mem
  let j : P.even := ⟨a,z,ha⟩
  apply (Submodule.smul_mem_iff D (P.q.nz j)).mp
  rw [← map_smul]
  exact h j

theorem pos (h : ∀ a, P.G.χ a P.t = 1 → ∀ u, f (P.Z a u) ∈ D) :
    ∀ x ∈ P.pos, f x ∈ D := by
  suffices P.pos ≤ D.comap f from fun x hx => this hx
  apply WeightBlocks.all
  intro a ha x hx
  have n := OddLayers.val P.G P.p ha
  have g : (x : L) ∈ range (P.Z a) := by
    rw [OddAtlas.onto P.G P.p P.q n]
    exact ⟨WeightBlocks.inside ha x hx,x.property⟩
  obtain ⟨u,e⟩ := g
  change f (x : L) ∈ D
  rw [← e]; exact h a n u

theorem mid (t : ∀ x ∈ P.W 0, f x ∈ D)
    (h : ∀ j, ∀ A ∈ operators P.form, ∀ x, P.rep j A x → f x ∈ D) : ∀ x ∈ P.mid, f x ∈ D := by
  suffices P.mid ≤ D.comap f from fun x hx => this hx
  apply WeightBlocks.all
  intro a ha x hx
  by_cases z : a = 0
  · subst a; exact t _ x.property
  let j : P.even := ⟨a,z,ha⟩
  obtain ⟨A,⟨d,r⟩,_⟩ := P.T.full j x (WeightBlocks.inside ha x hx) x.property
  exact h j A d x r

theorem odd (m : ∀ x ∈ P.pos, f x ∈ D) (h : ∀ a, P.G.χ a P.t = 1 → ∀ u, f (P.V a u) ∈ D) :
    ∀ x ∈ SpecialSizes.eig P.t (1 : k), f x ∈ D := by
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero D).mp
  exact LayerSpan.onOdd P.G P.p P.h P.q (D.mkQ.comp f)
    (fun x hx => (Submodule.Quotient.mk_eq_zero D).mpr (m x hx))
    (fun a ha u => (Submodule.Quotient.mk_eq_zero D).mpr (h a ha u)) x hx

theorem even (m : ∀ x ∈ P.mid, f x ∈ D) (h : ∀ j, f (P.low j) ∈ D) :
    ∀ x ∈ SpecialSizes.eig P.t (0 : k), f x ∈ D := by
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero D).mp
  exact LayerSpan.onEven P.G P.p P.h P.q (D.mkQ.comp f)
    (fun x hx => (Submodule.Quotient.mk_eq_zero D).mpr (m x hx))
    (fun j => (Submodule.Quotient.mk_eq_zero D).mpr (h j)) x hx

end LieCharTwo.TableSpan
