import LieCharTwo.TwoCycle

namespace LieCharTwo.TwoExtreme

open Module LinearMap Corrections FilteredOrder RelativeMaps FiveLayers FilteredTorus TwoCycle

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U T : Submodule k L} (p : Laws S O Y M U) {C : C2 k L}

local notation "A" => (LieAlgebra.ad k L : C2 k L)

variable (c : Closed p T C) {x y z : L}

omit [CharP k 2] in
include c in
theorem vanish (hx : x ∈ U) (hz : z ∈ O) : C x z = 0 := by
  have g := c.ord 2 (-1) x hx z (FourCycle.odd_mem p hz)
  rw [show (2 : ℤ) + -1 + 2 = 3 by decide,(flag p).hi] at g
  exact g

omit [CharP k 2] in
include c in
theorem top (x : L) (hy : y ∈ U) : C x y ∈ U := by
  have g := c.ord (-2) 2 x (by rw [(flag p).lo]; trivial) y hy
  rw [show (-2 : ℤ) + 2 + 2 = 2 by decide] at g
  exact g

include c in
theorem opposite (hx : x ∈ S) (hy : y ∈ U) (hz : z ∈ O) (g : ⁅x,y⁆ ∈ T) (e : C x y = 0)
    (odd : C x ⁅y,z⁆ ∈ O) (od : C x z ∈ O) : C x ⁅y,z⁆ = ⁅y,C x z⁆ := by
  have d := c.jac (-2) 2 (-1) x (by rw [(flag p).lo]; trivial) y hy z (FourCycle.odd_mem p hz)
  rw [show (-2 : ℤ)+2+ -1+3 = 2 by decide] at d
  change ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y) ∈ U at d
  have f : ⁅z,x⁆ ∈ O := by rw [TwoCycle.lie (k := k)]; exact p.so _ hx _ hz
  rw [e,zero_lie,vanish p c hy hz,zero_lie,zero_add,zero_add,TwoCycle.sym p c z x,
    TwoCycle.lie (k := k) (C x z), (c.rel.2 _ g).1,zero_add,TwoCycle.sym p c ⁅y,z⁆ x,
    TwoCycle.sym p c ⁅z,x⁆ y,vanish p c hy f,add_zero] at d
  have u := Submodule.disjoint_def.mp p.co.disjoint _ (p.ys (p.uy d)) (O.add_mem (p.mo (p.uo _ hy _ od)) odd)
  rw [← neg (k := k) ⁅y,C x z⁆]
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans u)

variable {E : Type*} [AddCommGroup E] [Module k E] (π : L →ₗ[k] E)

include c in
theorem lows (kill : ∀ v ∈ Y ⊔ M, π v = 0) (x y : L) (hz : z ∈ M) {u v : L}
    (a : ⁅y,z⁆ - u ∈ M) (b : ⁅x,z⁆ - v ∈ M) :
    π ⁅C x y,z⁆ + π ⁅x,C y z⁆ + π ⁅y,C x z⁆ + (π (C x u) + π (C y v)) = 0 := by
  have d := c.jac (-2) (-2) 1 x (by rw [(flag p).lo]; trivial) y (by rw [(flag p).lo]; trivial) z (Submodule.mem_sup_left hz)
  have t := kill _ d
  change π (⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y)) = 0 at t
  have f (w : L) {r : L} (h : r ∈ M) := kill _ ((sup_le le_sup_right (p.uy.trans le_sup_left) : M ⊔ U ≤ Y ⊔ M) (right p c w h))
  have g := f x a
  have h := f y b
  rw [map_sub,map_sub,sub_eq_zero] at g h
  rw [map_add,map_add,map_add,map_add,map_add,TwoCycle.lie (k := k) (C y z),TwoCycle.sym p c z x,
    TwoCycle.lie (k := k) (C x z),f _ hz,zero_add,TwoCycle.sym p c ⁅y,z⁆ x,g,
    TwoCycle.sym p c ⁅z,x⁆ y,TwoCycle.lie (k := k) z x,h] at t
  exact t

include c in
theorem pair (kill : ∀ v ∈ Y ⊔ O, π v = 0) (hx : x ∈ S) (hy : y ∈ O) (hz : z ∈ O)
    {u v w : L} (a : C x y - u ∈ M) (b : C x z - v ∈ M) (g : ⁅y,z⁆ - w ∈ Y) :
    π ⁅u,z⁆ + π ⁅C y z,x⁆ + π ⁅y,v⁆ + π (C x w) = 0 := by
  have d := c.jac (-2) (-1) (-1) x (by rw [(flag p).lo]; trivial) y (FourCycle.odd_mem p hy) z (FourCycle.odd_mem p hz)
  have t := kill _ d
  change π (⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y)) = 0 at t
  have f {r s : L} (hr : r ∈ O) (hs : s ∈ O) : π (C r s) = 0 := by
    have e := c.ord (-1) (-1) r (FourCycle.odd_mem p hr) s (FourCycle.odd_mem p hs)
    exact kill _ ((sup_le_sup_left p.mo Y : Y ⊔ M ≤ Y ⊔ O) e)
  have h := kill _ ((sup_le_sup_left p.mo Y : Y ⊔ M ≤ Y ⊔ O) (TwoCycle.middle p c x g))
  have i := kill _ (Submodule.mem_sup_left (p.mix _ a _ hz))
  have j := kill _ (Submodule.mem_sup_left (p.mix _ b _ hy))
  rw [map_sub,map_sub,sub_eq_zero] at h
  rw [sub_lie,map_sub,sub_eq_zero] at i j
  have r : ⁅z,x⁆ ∈ O := by rw [TwoCycle.lie (k := k)]; exact p.so _ hx _ hz
  rw [map_add,map_add,map_add,map_add,map_add,i,TwoCycle.sym p c z x,j,TwoCycle.lie (k := k) v y,
    f (p.so _ hx _ hy) hz,f r hy,TwoCycle.sym p c ⁅y,z⁆ x,h,zero_add,add_zero] at t
  exact t

end LieCharTwo.TwoExtreme
