import LieCharTwo.SwitchFrame
import LieCharTwo.PlaneIntersection

namespace LieCharTwo.SwitchRank

open Module LinearMap SectionWeights FullEight SwitchAxis

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  [FiniteDimensional k L] {T : Frame k L n} (p : Data T) {i : Index n} (u : Axis T i)

include p in
theorem fixed {x y : L} (m : x ∈ T.X i) (l : y ∈ T.X i) : ⁅F u x,F u y⁆ = ⁅x,y⁆ := by
  have t : ⁅⁅u.v,x⁆,⁅u.v,y⁆⁆ ∈ J T 0 :=
    SectionWeights.mem (T.same_mem_H u.wt m) (T.same_mem_H u.wt l)
  rw [SectionWeights.zero p,Submodule.mem_bot] at t
  have e : ⁅⁅u.v,x⁆,y⁆ = 0 := by
    rw [p.act _ (T.same_mem_H u.wt m) _ _ l,FullEight.diagonal p u.wt m,zero_smul]
  have f : ⁅x,⁅u.v,y⁆⁆ = 0 := by
    rw [← lie_skew,p.act _ (T.same_mem_H u.wt l) _ _ m,FullEight.diagonal p u.wt l,zero_smul,neg_zero]
  rw [value u m,value u l,u.fixed,add_zero,one_smul,one_smul,add_lie,lie_add,lie_add,t,e,f,
    add_zero,add_zero,add_zero]

include p in
theorem axis : J (SwitchFrame.frame u) i = J T i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [SwitchFrame.weight] at hx hy
    obtain ⟨v,m,rfl⟩ := hx
    obtain ⟨w,l,rfl⟩ := hy
    rw [fixed p u m l]
    exact SectionWeights.mem m l
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [← fixed p u hx hy]
  apply SectionWeights.mem
  · rw [SwitchFrame.weight]; exact ⟨_,hx,rfl⟩
  rw [SwitchFrame.weight]; exact ⟨_,hy,rfl⟩

def Uniform (T : Frame k L n) (m : ℕ) := ∀ j, j ≠ 0 → finrank k (J T j) = m

include p in
theorem preserve [IsAlgClosed k] (d : Data (SwitchFrame.frame u)) (h : i ≠ 0) {m : ℕ}
    (e : Uniform T m) : Uniform (SwitchFrame.frame u) m := by
  intro j n
  have r : finrank k (J (SwitchFrame.frame u) i) = m := by rw [axis p u,e _ h]
  by_cases c : j = i
  · rwa [c]
  exact (PlaneIntersection.uniform d n h c).trans r

end LieCharTwo.SwitchRank
