import LieCharTwo.SwitchDiagonal

namespace LieCharTwo.SwitchAxis

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

structure Axis (T : Frame k L n) (i : Index n) where
  v : L
  wt : v ∈ T.X i
  c : Index n → k
  add : ∀ a b, c (a+b) = c a + c b
  fixed : c i = 0
  nz : ∀ a, 1 + c a ≠ 0
  C : LieDerivation k L L
  diag : ∀ a, ∀ x ∈ T.X a, C x = c a • x
  sq : ∀ a, ∀ x ∈ T.X a, ⁅v,⁅v,x⁆⁆ = (c a ^ 2 + c a) • x

variable {T : Frame k L n} {i a : Index n} (p : Data T) (u : Axis T i) {x y : L}

def Y := ad k L u.v + u.C

def F : End k L := LinearMap.id + (Y u).toLinearMap

theorem value (m : x ∈ T.X a) : F u x = (1 + u.c a) • x + ⁅u.v,x⁆ := by
  change x + (ad k L u.v x + u.C x) = _
  rw [ad_apply,u.diag _ _ m,add_smul,one_smul,add_comm ⁅u.v,x⁆,add_assoc]

theorem same (a : Index n) : u.c (i+a) = u.c a := by rw [u.add,u.fixed,zero_add]

theorem again (m : x ∈ T.X a) : F u (F u x) = (1 + u.c a) • x := by
  rw [value u m,map_add,map_smul,value u m,value u (T.bracket_mem u.wt m),
    same,u.sq _ _ m,smul_add,add_assoc,← add_assoc ((1+u.c a) • ⁅u.v,x⁆),
    double_zero k,zero_add,smul_smul,← add_smul,← sq,CharTwo.add_sq,one_pow,
    add_assoc,← add_assoc (u.c a ^ 2),PencilElimination.twice (k := k),zero_add]

theorem move (m : x ∈ T.X a) : Y u (F u x) = ⁅u.v,x⁆ := by
  have g := again u m
  change F u x + Y u (F u x) = _ at g
  apply add_left_cancel (a := F u x)
  rw [g,value u m,add_assoc,double_zero k,add_zero]

theorem new_diag (m : x ∈ T.X a) : u.C (F u x) = u.c a • F u x := by
  rw [value u m,map_add,map_smul,u.diag _ _ m,u.diag _ _ (T.bracket_mem u.wt m),
    same,smul_add,smul_comm]

theorem scalar (D : LieDerivation k L L) (r s : k) (v : D u.v = s • u.v)
    (w : D x = r • x) (m : x ∈ T.X a) :
    D (F u x) = r • F u x + s • ⁅u.v,x⁆ := by
  rw [value u m,map_add,map_smul,D.apply_lie_eq_add,v,w,smul_lie,lie_smul,smul_add,
    smul_comm (1+u.c a)]
  module

theorem tor (m : x ∈ T.X a) (l : y ∈ T.H) :
    ⁅F u y,F u x⁆ = (p.χ a y + u.c a * p.χ i y) • F u x := by
  have g := scalar u (ad k L y) (p.χ a y) (p.χ i y)
    (by rw [ad_apply,p.act y l i _ u.wt]) (by rw [ad_apply,p.act y l a _ m]) m
  rw [ad_apply] at g
  have e := move u m
  rw [Y,LieDerivation.add_apply,ad_apply,new_diag u m] at e
  have r : ⁅u.v,y⁆ = p.χ i y • u.v := by
    rw [← lie_skew,p.act y l _ _ u.wt,neg_eq_of_add_eq_zero_left (double_zero k _)]
  have z : u.c 0 = 0 := SwitchDiagonal.zero u.c u.add
  rw [value u (a := 0) l,z,add_zero,one_smul,r,add_lie,g,smul_lie,add_assoc,
    ← smul_add,← e,add_right_comm, double_zero k,zero_add,smul_smul,mul_comm (p.χ i y),add_smul]

variable [FiniteDimensional k L]

theorem bijective : Function.Bijective (F u) := by
  have r : Function.Surjective (F u) := by
    apply range_eq_top.mp
    apply top_le_iff.mp
    rw [← T.span_weights]
    apply iSup_le
    intro b x m
    exact ⟨(1+u.c b)⁻¹ • F u x,by rw [map_smul,again u m,inv_smul_smul₀ (u.nz b)]⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr r,r⟩

end LieCharTwo.SwitchAxis
