import LieCharTwo.SwitchRank
import LieCharTwo.SwitchForms

namespace LieCharTwo.AxisPairs

open Module LinearMap SectionWeights FullEight SwitchAxis

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} (p : Data T) {i a : Index n} (u : Axis T i) {x y : L}

include p in
theorem stationary (m : x ∈ T.H) (e : p.χ i x = 0) : F u x = x := by
  have z : u.c 0 = 0 := SwitchDiagonal.zero u.c u.add
  rw [value u (a := 0) m,z,add_zero,one_smul,← lie_skew,p.act _ m _ _ u.wt,e,
    zero_smul,neg_zero,add_zero]

include p in
theorem forward (ni : i ≠ 0) (na : a ≠ 0) (e : i ≠ a) :
    CubicCriterion.RegularPair ((SwitchFrame.frame u).X i) ((SwitchFrame.frame u).X a) := by
  rw [SwitchFrame.weight,SwitchFrame.weight]
  rintro _ ⟨x,m,rfl⟩ nx
  have n : x ≠ 0 := fun h => nx (by rw [h,map_zero])
  obtain ⟨y,l,q⟩ := FullEight.witness p ⟨ni,na,e⟩ m n
  refine ⟨_,⟨y,l,rfl⟩,_,q,?_⟩
  rintro _ ⟨z,t,rfl⟩
  have w := FullEight.diagonal p m l
  have h := tor p u t (T.same_mem_H m l)
  rw [stationary p u (T.same_mem_H m l) w,w,mul_zero,add_zero] at h
  rw [SwitchRank.fixed p u m l]
  exact h

theorem row (m : x ∈ T.X a) (l : y ∈ T.X a) :
    p.χ i (SwitchForms.pair u a x y) = (1 + u.c a) * p.χ i ⁅x,y⁆ := by
  have t := T.bracket_mem m (T.bracket_mem u.wt l)
  rw [add_left_comm,SectionWeights.twice,add_zero] at t
  rw [SwitchForms.pair,lie_lie u.v x ⁅u.v,y⁆,u.sq _ _ l,lie_smul,map_add,map_smul,
    map_sub,FullEight.diagonal p u.wt t,map_smul,smul_eq_mul,smul_eq_mul]
  ring

include p in
theorem reverse (ni : i ≠ 0) (na : a ≠ 0) (e : i ≠ a) :
    CubicCriterion.RegularPair ((SwitchFrame.frame u).X a) ((SwitchFrame.frame u).X i) := by
  rw [SwitchFrame.weight,SwitchFrame.weight]
  rintro _ ⟨x,m,rfl⟩ nx
  have n : x ≠ 0 := fun h => nx (by rw [h,map_zero])
  obtain ⟨y,l,q⟩ := FullEight.witness p ⟨na,ni,e.symm⟩ m n
  refine ⟨_,⟨y,l,rfl⟩,_,mul_ne_zero (u.nz a) q,?_⟩
  rintro _ ⟨z,t,rfl⟩
  rw [SwitchForms.bracket u m l,tor p u t (SwitchForms.mem u m l),u.fixed,zero_mul,add_zero,
    row p u m l]

end LieCharTwo.AxisPairs
