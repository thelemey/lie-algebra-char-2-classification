import LieCharTwo.FourCycle

namespace LieCharTwo.TwoCycle

open Module LinearMap Corrections FilteredOrder RelativeMaps FiveLayers FilteredTorus

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U T : Submodule k L} (p : Laws S O Y M U) {C : C2 k L}

local notation "A" => (LieAlgebra.ad k L : C2 k L)

structure Closed (p : Laws S O Y M U) (T : Submodule k L) (C : C2 k L) : Prop where
  rel : C ∈ binary T A
  ord : two (flag p) 2 C
  jac : three (flag p) 3 (d2 A C)

variable (c : Closed p T C) {x y z : L}

include k in
theorem neg (x : L) : -x = x := neg_eq_of_add_eq_zero_right (by
  rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul])

include k in
theorem lie (x y : L) : ⁅x,y⁆ = ⁅y,x⁆ := by rw [← lie_skew,neg (k := k)]

include c in
theorem sym (x y : L) : C x y = C y x := by rw [skew C c.rel.1 y x,neg (k := k)]

omit [CharP k 2] in
include c in
theorem middle (x : L) (hy : y ∈ Y) : C x y ∈ Y ⊔ M := by
  have t := c.ord (-2) 0 x (by rw [(flag p).lo]; trivial) y (Submodule.mem_sup_left hy)
  rw [show (-2 : ℤ)+0+2 = 0 by decide] at t
  exact t

omit [CharP k 2] in
include c in
theorem upper (hy : y ∈ Y) (hz : z ∈ O) : C y z ∈ M ⊔ U :=
  c.ord 0 (-1) y (Submodule.mem_sup_left hy) z (FourCycle.odd_mem p hz)

omit [CharP k 2] in
include c in
theorem right (x : L) (hz : z ∈ M) : C x z ∈ M ⊔ U := by
  have t := c.ord (-2) 1 x (by rw [(flag p).lo]; trivial) z (Submodule.mem_sup_left hz)
  rw [show (-2 : ℤ)+1+2 = 1 by decide] at t
  exact t

variable {E : Type*} [AddCommGroup E] [Module k E]
  (π : L →ₗ[k] E) (kill : ∀ v ∈ Y ⊔ M, π v = 0)

omit [CharP k 2] in
include c kill in
theorem lift (hy : y ∈ Y) (hz : z ∈ O) : π (C y z) = 0 :=
  kill _ ((sup_le le_sup_right (p.uy.trans le_sup_left) : M ⊔ U ≤ Y ⊔ M) (upper p c hy hz))

include c kill in
theorem project (hx : x ∈ S) (hy : y ∈ Y) (hz : z ∈ O) {x' z' u : L}
    (a : ⁅y,x⁆ - x' ∈ Y) (b : ⁅y,z⁆ - z' ∈ M) (d : C x z - u ∈ M) :
    π ⁅C x y,z⁆ + π ⁅x,C y z⁆ + π ⁅y,u⁆ + (π (C x' z) + π (C x z')) = 0 := by
  have j := c.jac (-2) 0 (-1) x (by rw [(flag p).lo]; trivial) y (Submodule.mem_sup_left hy)
    z (FourCycle.odd_mem p hz)
  have t := kill _ j
  change π (⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y)) = 0 at t
  have g := lift p c π kill a hz
  have h := kill _ ((sup_le le_sup_right (p.uy.trans le_sup_left) : M ⊔ U ≤ Y ⊔ M) (right p c x b))
  have f := kill _ (Submodule.mem_sup_right (p.ym _ hy _ d))
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at g
  rw [map_sub,map_sub,sub_eq_zero] at h
  rw [lie_sub,map_sub,sub_eq_zero] at f
  rw [map_add,map_add,map_add,map_add,map_add,lie (k := k) (C y z),sym p c z x,
    lie (k := k) (C x z),f,lie (k := k) x y,g,sym p c _ x,h,
    sym p c ⁅z,x⁆ y,lift p c π kill hy (show ⁅z,x⁆ ∈ O by rw [lie (k := k)]; exact p.so _ hx _ hz),add_zero] at t
  exact t

end LieCharTwo.TwoCycle
