import LieCharTwo.PlaneModel
import LieCharTwo.Centralizer

namespace LieCharTwo.PlaneFrame

open Module LinearMap PlaneModel

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] (p : Plane k L)

include p in
theorem inner (D : LieDerivation k L L) (hD : D ∈ envelope k L) : D ∈ range (ad k L) := by
  let J := range (ad k L)
  change Generated D at hD
  induction hD with
  | base x => exact ⟨_,rfl⟩
  | add _ _ u v => exact J.add_mem u v
  | smul r _ u => exact J.smul_mem r u
  | bracket _ _ _ v => exact bracket_inner _ v
  | sq _ u =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,e⟩ := p.squares x
    refine ⟨y,?_⟩
    ext z
    rw [square_apply,ad_apply,ad_apply,ad_apply,e]

def op (i : Fin 2) : LieDerivation k L L := ad k L (![p.H,p.K] i)

theorem independent : LinearIndependent k (op p) := by
  letI := PlaneModel.simple p
  apply Fintype.linearIndependent_iff.mpr
  intro a e i
  rw [Fin.sum_univ_two] at e
  change a 0 • ad k L p.H + a 1 • ad k L p.K = 0 at e
  rw [← map_smul (ad k L),← map_smul (ad k L),← map_add,← map_zero (ad k L)] at e
  obtain ⟨x,y⟩ := PlaneModel.independent p (simple_ad_injective e)
  fin_cases i
  · exact x
  · exact y

def frame : Frame k L 2 where
  op := op p
  inside _ := ad_mem _
  independent := independent p
  commute := by
    intro i j z
    have e : ⁅![p.H,p.K] i,![p.H,p.K] j⁆ = 0 := by
      fin_cases i <;> fin_cases j
      · exact lie_self _
      · exact p.hk
      · exact PlaneModel.kh p
      · exact lie_self _
    simp only [op,ad_apply]
    rw [leibniz_lie,e,zero_lie,zero_add]
  idem := by
    intro i z
    simp only [op,ad_apply]
    fin_cases i
    · exact (PlaneModel.idem p z).1
    · exact (PlaneModel.idem p z).2

theorem self : (frame p).SelfCentralizing := by
  letI := PlaneModel.simple p
  intro D h
  obtain ⟨x,rfl⟩ := inner p D h.1
  have act (i : Fin 2) : ⁅![p.H,p.K] i,x⁆ = 0 := by
    apply simple_ad_injective (k := k)
    rw [map_zero,← ad_apply (k := k),← bracket_ad]
    exact h.2 i
  obtain ⟨r,s,e⟩ := PlaneModel.diagonal p (act 0) (act 1)
  rw [e,map_add,map_smul,map_smul]
  have mem (i : Fin 2) : op p i ∈ Submodule.span k (Set.range (frame p).op) :=
    Submodule.subset_span ⟨i,rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ r (mem 0)) (Submodule.smul_mem _ s (mem 1))

end LieCharTwo.PlaneFrame
