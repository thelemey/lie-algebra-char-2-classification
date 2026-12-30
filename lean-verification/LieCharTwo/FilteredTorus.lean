import LieCharTwo.FilteredSix
import LieCharTwo.RelativeMaps
import LieCharTwo.FiveLayers

namespace LieCharTwo.FilteredTorus

open Module Corrections FilteredOrder FilteredSix RelativeMaps FiveLayers

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U : Submodule k L} (p : Laws S O Y M U)

def flag (p : Laws S O Y M U) : Flag k L := ⟨F O Y M U,anti p,rfl,rfl⟩

omit [CharP k 2] in
theorem faithful (inj : ∀ x ∈ S, (∀ y ∈ O, ⁅x,y⁆ = 0) → x = 0) :
    Faithful (flag p) (LieAlgebra.ad k L) := by
  intro x hx kill
  change x ∈ U at hx
  have m := p.ys (p.uy hx)
  apply inj x m
  intro y hy
  have a : ⁅x,y⁆ ∈ U := kill y (show y ∈ Y ⊔ O from (le_sup_right : O ≤ Y ⊔ O) hy)
  exact (Submodule.disjoint_def.mp p.co.disjoint) _ (p.ys (p.uy a)) (p.so x m y hy)

theorem degree (E : End k L) (even : ∀ x ∈ S, E x = 0) (odd : ∀ x ∈ O, E x = x) :
    Degree (flag p) E := by
  intro i x hx
  change x ∈ F O Y M U i at hx
  change _ ∈ F O Y M U (i+1)
  by_cases a : i < -2
  · rw [F,ite_eq_left (by omega : i+1 ≤ -2)]; trivial
  by_cases b : 2 < i
  · have eq : F O Y M U i = ⊥ := by unfold F; split_ifs <;> first | omega | rfl
    rw [eq] at hx
    rw [show x = 0 from hx]; simp
  have two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  interval_cases i
  · have g : x ∈ S ⊔ O := by rw [p.co.sup_eq_top]; trivial
    obtain ⟨s,hs,o,ho,rfl⟩ := Submodule.mem_sup.mp g
    rw [map_add,even _ hs,odd _ ho,zero_add,Int.cast_neg,Int.cast_ofNat,two,neg_zero,zero_smul,sub_zero]
    exact (le_sup_right : O ≤ Y ⊔ O) ho
  · change x ∈ Y ⊔ O at hx
    obtain ⟨y,hy,o,ho,rfl⟩ := Submodule.mem_sup.mp hx
    have e : -(1 : k) = 1 := neg_eq_of_add_eq_zero_right (by rw [one_add_one_eq_two,two])
    rw [map_add,even _ (p.ys hy),odd _ ho,zero_add,Int.cast_neg,Int.cast_one,e,one_smul,
      show o - (y+o) = -y by abel]
    exact (le_sup_left : Y ≤ Y ⊔ M) (Y.neg_mem hy)
  · change x ∈ Y ⊔ M at hx
    obtain ⟨y,hy,m,hm,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,even _ (p.ys hy),odd _ (p.mo hm),zero_add,Int.cast_zero,zero_smul,sub_zero,zero_add]
    exact (le_sup_left : M ≤ M ⊔ U) hm
  · change x ∈ M ⊔ U at hx
    obtain ⟨m,hm,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,even _ (p.ys (p.uy hu)),odd _ (p.mo hm),add_zero,Int.cast_one,one_smul,
      show m - (m+u) = -u by abel]
    exact U.neg_mem hu
  · change x ∈ U at hx
    rw [even _ (p.ys (p.uy hx)),Int.cast_ofNat,two,zero_smul,sub_zero]; exact Submodule.zero_mem _

end LieCharTwo.FilteredTorus
