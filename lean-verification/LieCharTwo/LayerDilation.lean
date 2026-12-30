import LieCharTwo.Dilation
import LieCharTwo.FilteredTorus

namespace LieCharTwo.LayerDilation

open Module LinearMap FiveLayers FilteredTorus LieCharTwo.Dilation

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  {S O Y M U : Submodule k L} (p : Laws S O Y M U) (c : k) (u : End k L)

theorem leading (ev : ∀ x ∈ S, u x - (c^2)⁻¹ • x ∈ Y)
    (od : ∀ x ∈ O, u x - c⁻¹ • x ∈ M) (mid : ∀ x ∈ Y, u x - x ∈ U)
    (pos : ∀ x ∈ M, u x = c • x) (top : ∀ x ∈ U, u x = c^2 • x) :
    Leading (flag p) c u := by
  have stable (x) (hx : x ∈ O) : u x ∈ O := by
    simpa using O.add_mem (p.mo (od x hx)) (O.smul_mem c⁻¹ hx)
  have keep (x) (hx : x ∈ Y) : u x ∈ Y := by
    simpa using Y.add_mem (p.uy (mid x hx)) hx
  intro i x hx
  change x ∈ F O Y M U i at hx
  change _ ∈ F O Y M U (i+1)
  by_cases a : i < -2
  · rw [F,ite_eq_left (by omega : i+1 ≤ -2)]; trivial
  by_cases b : 2 < i
  · have eq : F O Y M U i = ⊥ := by unfold F; split_ifs <;> first | omega | rfl
    rw [eq] at hx
    rw [show x = 0 from hx]; simp
  interval_cases i
  · have g : x ∈ S ⊔ O := by rw [p.co.sup_eq_top]; trivial
    obtain ⟨s,hs,o,ho,rfl⟩ := Submodule.mem_sup.mp g
    rw [map_add,smul_add,add_sub_add_comm,zpow_neg,zpow_ofNat]
    exact Submodule.mem_sup.mpr ⟨_,ev _ hs,_,O.sub_mem (stable _ ho) (O.smul_mem _ ho),rfl⟩
  · obtain ⟨y,hy,o,ho,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ O from hx)
    rw [map_add,smul_add,add_sub_add_comm,zpow_neg_one]
    exact Submodule.mem_sup.mpr ⟨_,Y.sub_mem (keep _ hy) (Y.smul_mem _ hy),_,od _ ho,rfl⟩
  · obtain ⟨y,hy,m,hm,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ M from hx)
    rw [map_add,zpow_zero,one_smul,add_sub_add_comm,pos _ hm,add_comm (u y - y)]
    exact Submodule.mem_sup.mpr ⟨_,M.sub_mem (M.smul_mem c hm) hm,_,mid _ hy,rfl⟩
  · obtain ⟨m,hm,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ M ⊔ U from hx)
    rw [map_add,zpow_one,smul_add,add_sub_add_comm,pos _ hm,sub_self,zero_add,top _ hv]
    exact U.sub_mem (U.smul_mem _ hv) (U.smul_mem _ hv)
  · rw [top _ hx,zpow_ofNat,sub_self]; exact Submodule.zero_mem _

end LieCharTwo.LayerDilation
