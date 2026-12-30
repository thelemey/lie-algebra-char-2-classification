import LieCharTwo.TwoCycle

namespace LieCharTwo.TwoResult

open Module LinearMap Corrections FilteredOrder RelativeMaps FiveLayers FilteredTorus TwoCycle

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U T : Submodule k L} (p : Laws S O Y M U) {C : C2 k L}

local notation "A" => (LieAlgebra.ad k L : C2 k L)

variable (c : Closed p T C) {x y z : L}

structure Reduced (S O Y M : Submodule k L) (C : C2 k L) : Prop where
  low : ∀ x ∈ S, ∀ y ∈ O, C x y ∈ M
  mid : ∀ x ∈ Y, ∀ y ∈ O, C x y = 0
  pos : ∀ x ∈ S, ∀ y ∈ M, C x y = 0

variable (r : Reduced S O Y M C)

include c r in
theorem triple (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ M) (even : ⁅x,y⁆ ∈ S)
    (a : C x y ∈ Y) (b : C y z ∈ U) (d : C z x ∈ U) :
    ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ = 0 := by
  have t := c.jac (-1) (-1) 1 x (FourCycle.odd_mem p hx) y (FourCycle.odd_mem p hy) z (Submodule.mem_sup_left hz)
  rw [show (-1 : ℤ)+ -1+1+3 = 2 by decide] at t
  change ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y) ∈ U at t
  rw [r.pos _ even _ hz,TwoCycle.lie (k := k) y z,r.mid _ (p.mix _ hz _ hy) _ hx,
    r.mid _ (p.mix _ hz _ hx) _ hy,zero_add,zero_add,add_zero] at t
  exact Submodule.disjoint_def.mp p.co.disjoint _ (p.ys (p.uy t))
    (p.mo (M.add_mem (M.add_mem (p.ym _ a _ hz) (p.uo _ b _ hx)) (p.uo _ d _ hy)))

include c r in
theorem yy (inj : ∀ u ∈ U, (∀ v ∈ O, ⁅u,v⁆ = 0) → u = 0) (hx : x ∈ Y) (hy : y ∈ Y) : C x y = 0 := by
  have m : C x y ∈ U := c.ord 0 0 x (Submodule.mem_sup_left hx) y (Submodule.mem_sup_left hy)
  apply inj _ m
  intro z hz
  have t := c.jac 0 0 (-1) x (Submodule.mem_sup_left hx) y (Submodule.mem_sup_left hy) z (FourCycle.odd_mem p hz)
  rw [show (0 : ℤ)+0+ -1+3 = 2 by decide] at t
  change ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y) ∈ U at t
  rw [r.mid _ hy _ hz,TwoCycle.sym p c z x,r.mid _ hx _ hz,zero_lie,zero_lie,add_zero,add_zero,
    r.mid _ (p.yy _ hx _ hy) _ hz,TwoCycle.sym p c ⁅y,z⁆ x,TwoCycle.sym p c ⁅z,x⁆ y,
    TwoCycle.lie (k := k) z x,r.mid _ hx _ (p.so _ (p.ys hy) _ hz),
    r.mid _ hy _ (p.so _ (p.ys hx) _ hz),zero_add,zero_add,add_zero] at t
  exact Submodule.disjoint_def.mp p.co.disjoint _ (p.ys (p.uy t)) (p.mo (p.uo _ m _ hz))

variable (om : ∀ x ∈ O, ∀ y ∈ M, C x y = 0) (oo : ∀ x ∈ O, ∀ y ∈ O, C x y ∈ U)

include c r om oo in
theorem odd (hx : x ∈ O) : one (flag p) 2 (C x) := by
  intro j y hy
  by_cases a : j ≤ -2
  · apply (flag p).anti (by omega : j+2 ≤ 0)
    have m : y ∈ S ⊔ O := by rw [p.co.sup_eq_top]; trivial
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp m
    rw [map_add,TwoCycle.sym p c x v]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (r.low _ hv _ hx))
      (Submodule.mem_sup_left (p.uy (oo _ hx _ hw)))
  by_cases b : j = -1
  · subst j
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show y ∈ Y ⊔ O from hy)
    rw [map_add,TwoCycle.sym p c x v,r.mid _ hv _ hx,zero_add]
    exact Submodule.mem_sup_right (oo _ hx _ hw)
  have t : y ∈ Y ⊔ M := (flag p).anti (by omega : 0 ≤ j) hy
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add,TwoCycle.sym p c x v,r.mid _ hv _ hx,om _ hx _ hw,zero_add]
  exact Submodule.zero_mem _

variable (gen : ∀ Q : Submodule k L, (∀ x ∈ O, ∀ y ∈ O, ⁅x,y⁆ ∈ Q) → S ≤ Q)
  (m : ∀ i j, ∀ x ∈ (flag p).F i, ∀ y ∈ (flag p).F j, ⁅x,y⁆ ∈ (flag p).F (i+j+0))

set_option maxHeartbeats 1400000 in
include c r om oo gen m in
theorem low (x : L) : one (flag p) 1 (C x) := by
  intro j z hz
  let Q := ((flag p).F (j+1)).comap (C.flip z)
  have t : O ≤ Q := fun _ hx => (flag p).anti (by omega : j+1 ≤ j+2) (odd p c r om oo hx _ _ hz)
  have s : S ≤ Q := by
    apply gen
    intro x hx y hy
    have g := c.jac (-1) (-1) j x (FourCycle.odd_mem p hx) y (FourCycle.odd_mem p hy) z hz
    rw [show (-1 : ℤ)+ -1+j+3 = j+1 by omega] at g
    let R := (flag p).F (j+1)
    have a1 : ⁅C x y,z⁆ ∈ R := (flag p).anti (by omega : j+1 ≤ 2+j+0) (m 2 j _ (oo _ hx _ hy) z hz)
    have a2 : ⁅C y z,x⁆ ∈ R := (flag p).anti (by omega : j+1 ≤ j+2+ -1+0)
      (m _ _ _ (odd p c r om oo hy _ _ hz) _ (FourCycle.odd_mem p hx))
    have a3 : ⁅C z x,y⁆ ∈ R := by
      rw [TwoCycle.sym p c]
      exact (flag p).anti (by omega : j+1 ≤ j+2+ -1+0)
        (m _ _ _ (odd p c r om oo hx _ _ hz) _ (FourCycle.odd_mem p hy))
    have b : C ⁅y,z⁆ x ∈ R := by
      rw [TwoCycle.sym p c]
      exact (flag p).anti (by omega : j+1 ≤ -1+j+0+2)
        (odd p c r om oo hx _ _ (m _ _ _ (FourCycle.odd_mem p hy) z hz))
    have d : C ⁅z,x⁆ y ∈ R := by
      rw [TwoCycle.sym p c]
      exact (flag p).anti (by omega : j+1 ≤ j+ -1+0+2)
        (odd p c r om oo hy _ _ (m _ _ z hz _ (FourCycle.odd_mem p hx)))
    change ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y) ∈ R at g
    have q := R.sub_mem g (R.add_mem (R.add_mem a1 a2) a3)
    rw [add_sub_cancel_left] at q
    have e := R.sub_mem (R.sub_mem q d) b
    rw [add_sub_cancel_right,add_sub_cancel_right] at e
    exact e
  have h := sup_le s t
  rw [p.co.sup_eq_top] at h
  exact h (show x ∈ (⊤ : Submodule k L) from trivial)

include c r om oo gen m in
theorem raise (inj : ∀ u ∈ U, (∀ v ∈ O, ⁅u,v⁆ = 0) → u = 0) : two (flag p) 3 C := by
  have mid {x y : L} (h : x ∈ Y) (g : y ∈ (flag p).F (-1)) : C x y = 0 := by
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show y ∈ Y ⊔ O from g)
    rw [map_add,yy p c r inj h hv,r.mid _ h _ hw,zero_add]
  have high {x y : L} (h : x ∈ (flag p).F 0) (g : y ∈ (flag p).F (-1)) : C x y = 0 := by
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ M from h)
    rw [map_add,LinearMap.add_apply,mid hv g,zero_add,TwoCycle.sym p c]
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp (show y ∈ Y ⊔ O from g)
    rw [map_add,LinearMap.add_apply,r.pos _ (p.ys hu) _ hw,om _ hz _ hw,zero_add]
  intro i j x hx y hy
  by_cases a : i ≤ -2
  · exact (flag p).anti (by omega : i+j+3 ≤ j+1) (low p c r om oo gen m x j y hy)
  by_cases b : j ≤ -2
  · rw [TwoCycle.sym p c]
    exact (flag p).anti (by omega : i+j+3 ≤ i+1) (low p c r om oo gen m y i x hx)
  by_cases h : 0 ≤ i
  · rw [high ((flag p).anti h hx) ((flag p).anti (by omega : -1 ≤ j) hy)]
    exact Submodule.zero_mem _
  by_cases g : 0 ≤ j
  · rw [TwoCycle.sym p c,high ((flag p).anti g hy) ((flag p).anti (by omega : -1 ≤ i) hx)]
    exact Submodule.zero_mem _
  obtain rfl : i = -1 := by omega
  obtain rfl : j = -1 := by omega
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ O from hx)
  rw [map_add,LinearMap.add_apply,mid hv hy,zero_add]
  exact (flag p).anti (by decide : (-1 : ℤ)+ -1+3 ≤ -1+2) (odd p c r om oo hw _ _ hy)

end LieCharTwo.TwoResult
