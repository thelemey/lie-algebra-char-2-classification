import LieCharTwo.OddNeighbors
import LieCharTwo.SpinLift

namespace LieCharTwo.OddAction

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors

universe v
variable {k : Type*} {L : Type v} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} (p : Data G i N d t)
  (s : finrank k (range (N i)) = 4) (nj : j ≠ 0) (hj : G.χ j t = 0) (ha : G.χ a t = 1)


variable (u : Compatible G N) (e : j+a = b) (f : j+b = a)

def gamma : W j →ₗ[k] End k (W a × W b) :=
  LinearMap.mk₂ k (fun x z => (SpecialRanks.mul G f x z.2,SpecialRanks.mul G e x z.1))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

omit [FiniteDimensional k L] in
theorem weyl (x y : W j) (v : W a × W b) : gamma G e f x (gamma G e f y v) =
    gamma G e f y (gamma G e f x v) + form W G.χ j a x y • v := by
  have t := cliff G f e x y v.2
  have A : form W G.χ j b x y = form W G.χ j a x y := by rw [← e,along G]
  rw [A] at t
  have comm {V : Type v} [AddCommGroup V] [Module k V] {x y z : V} (h : x+y=z) : x=y+z := by
    rw [← h,add_left_comm,PencilElimination.twice (k := k),add_zero]
  exact Prod.ext (comm (cliff G e f x y v.1)) (comm t)

omit [CharP k 2] [FiniteDimensional k L] in
include u in
theorem lift (x : W j) (v : W a × W b) :
    (N a).prodMap (N b) (gamma G e f x v) = gamma G e f x ((N a).prodMap (N b) v) + gamma G e f (N j x) v := by
  exact Prod.ext ((u f x v.2).trans (add_comm _ _)) ((u e x v.1).trans (add_comm _ _))

omit [CharP k 2] [FiniteDimensional k L] in
theorem square (x : W j) (sx : G.sqr x = 0) (v : W a × W b) : gamma G e f x (gamma G e f x v) = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    change ⁅(x : L),⁅(x : L),(v.1 : L)⁆⁆ = 0
    rw [← G.restricted,sx,zero_lie]
  apply Subtype.ext
  change ⁅(x : L),⁅(x : L),(v.2 : L)⁆⁆ = 0
  rw [← G.restricted,sx,zero_lie]

include p s ha e hj in
theorem full : range ((N a).prodMap (N b)) = ker ((N a).prodMap (N b)) := by
  rw [LinearMap.range_prodMap,LinearMap.ker_prodMap,(image G p s ha).2,(image G p s (odd G p hj ha e)).2]

include p s nj hj ha u in
theorem apply_pair (rigid : SpinScalar.TrivialComm (gamma G e f)) {x y : W j}
    (xy : form W G.χ j i (N j x) y = 1) (sx : G.sqr (N j x) = 0) :
    range (SpecialRanks.mul G e (N j x)) = range (N b) ∧
    ker (SpecialRanks.mul G e (N j x)) = range (N a) ∧ G.sqr (N j y) ≠ 0 := by
  have t := (even G p nj hj).2
  have r := full G p s hj ha e
  have alt' (w : W j) : form W G.χ j a (N j w) w = 0 := by rw [common G p nj hj ha,alt G p nj hj]
  have q := (common G p nj hj ha x y).trans xy
  have z (v : W a × W b) : (N a).prodMap (N b) ((N a).prodMap (N b) v) = 0 :=
    Prod.ext (p.nil _ v.1) (p.nil _ v.2)
  obtain ⟨A,C⟩ := SpinLift.image _ _ alt' t (p.nil _) q _ _ rigid (weyl G e f) (lift G u e f) z (square G e f _ sx) r
  rw [range_prodMap] at A C
  have m (v : W a) : gamma G e f (N j x) (v,0) = (0,SpecialRanks.mul G e (N j x) v) :=
    Prod.ext (map_zero _) rfl
  refine ⟨?_,?_,?_⟩
  · ext v
    constructor
    · rintro ⟨w,rfl⟩
      have g := mem_range_self (gamma G e f (N j x)) (w,0)
      rw [A,m] at g
      exact g.2
    intro h
    obtain ⟨w,hw⟩ := A.symm ▸ (show ((0 : W a),v) ∈ (range (N a)).prod (range (N b)) from ⟨Submodule.zero_mem _,h⟩)
    exact ⟨w.1,congrArg Prod.snd hw⟩
  · ext w
    have g : (w,(0 : W b)) ∈ ker (gamma G e f (N j x)) ↔ w ∈ range (N a) := by rw [C]; simp
    simpa only [mem_ker,m,Prod.mk_eq_zero,eq_self_iff_true,true_and] using g
  let : Nontrivial (W a) := finrank_pos_iff.mp (by rw [G.dim _ (nz G p ha)]; decide : 0 < finrank k (W a))
  intro h
  exact SpinLift.nonsingular _ _ alt' t (p.nil _) q _ _ rigid (weyl G e f) (lift G u e f) z (square G e f _ sx) r
    (square G e f _ h)

end LieCharTwo.OddAction
