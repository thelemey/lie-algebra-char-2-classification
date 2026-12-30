import LieCharTwo.FourCycle

namespace LieCharTwo.FourGauge

open Module LinearMap Corrections FilteredOrder RelativeMaps FiveLayers FilteredTorus FourCycle

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U T : Submodule k L} (p : Laws S O Y M U) {C : C2 k L}

local notation "A" => LieAlgebra.ad k L

def Generated (S O : Submodule k L) := ∀ Q : Submodule k L,
  (∀ x ∈ O, ∀ y ∈ O, ⁅x,y⁆ ∈ Q) → S ≤ Q

variable (c : FourCycle.Closed p T C) (gen : Generated S O) {f : End k L}
  (im : ∀ x, f x ∈ U) (kill : ∀ x ∈ Y ⊔ O, f x = 0)

omit [CharP k 2] in
include im kill in
theorem order : one (flag p) 4 f := by
  intro i x hx
  by_cases e : i ≤ -2
  · exact (flag p).anti (by omega : i+4 ≤ 2) (show f x ∈ (flag p).F 2 from im x)
  have t := (flag p).anti (by omega : -1 ≤ i) hx
  change x ∈ Y ⊔ O at t
  rw [kill _ t]; exact Submodule.zero_mem _

omit [CharP k 2] in
include c gen kill in
theorem relative (tor : T ≤ Y) (e : ∀ x ∈ O, ∀ y ∈ O, f ⁅x,y⁆ = C x y) :
    f ∈ unary T A := by
  intro t ht
  have s := p.ys (tor ht)
  refine ⟨kill _ (Submodule.mem_sup_left (tor ht)),?_⟩
  let D := f.comp (A t) - (A t).comp f
  have a : S ≤ ker D := by
    apply gen
    intro x hx y hy
    change f ⁅t,⁅x,y⁆⁆ - ⁅t,f ⁅x,y⁆⁆ = 0
    have g : ⁅t,C x y⁆ = C ⁅t,x⁆ y + C x ⁅t,y⁆ := (c.rel.2 t ht).2 _ _
    rw [leibniz_lie,map_add,e x hx y hy,e _ (p.so _ s _ hx) y hy,e x hx _ (p.so _ s _ hy),g,sub_self]
  have b : O ≤ ker D := by
    intro x hx
    change f ⁅t,x⁆ - ⁅t,f x⁆ = 0
    rw [kill _ (Submodule.mem_sup_right hx),kill _ (Submodule.mem_sup_right (p.so _ s _ hx)),lie_zero,sub_self]
  have w := sup_le a b
  rw [p.co.sup_eq_top] at w
  exact fun x => sub_eq_zero.mp (show f (A t x) - A t (f x) = 0 from mem_ker.mp (w (show x ∈ (⊤ : Submodule k L) from trivial)))

omit [CharP k 2] in
include c in
theorem correct (m : two (flag p) 0 (A : C2 k L)) (r : f ∈ unary T A) (a : one (flag p) 4 f) :
    FourCycle.Closed p T (C + d1 A f) := by
  have law := FilteredAction.law T
  refine ⟨(binary T A).add_mem c.rel (RelativeMaps.relative law _ r),?_,?_⟩
  · intro i j x hx y hy
    have a1 := m _ _ _ (a _ _ hx) y hy
    have a2 := m _ _ x hx _ (a _ _ hy)
    have a3 := a _ _ (m i j x hx y hy)
    rw [show i+4+j+0 = i+j+4 by omega] at a1
    rw [show i+(j+4)+0 = i+j+4 by omega] at a2
    rw [add_zero] at a3
    exact Submodule.add_mem _ (c.ord i j x hx y hy) (Submodule.sub_mem _ (Submodule.add_mem _ a1 a2) a3)
  have z : d2 A (d1 A f) = 0 := mem_ker.mp (complex _ law.jac (mem_range_self _ f))
  rw [map_add,z,add_zero]; exact c.jac

omit [CharP k 2] in
include c gen in
theorem raise (zero : ∀ x, ∀ y ∈ O, C x y = 0) : two (flag p) 5 C := by
  have left (x : L) (hx : x ∈ O) (y : L) : C x y = 0 := by
    rw [skew C c.rel.1 y x,zero _ _ hx,neg_zero]
  have low {j : ℤ} (z : L) (hz : z ∈ (flag p).F j) : ∀ x, C x z ∈ (flag p).F (j+3) := by
    let Q := ((flag p).F (j+3)).comap (C.flip z)
    have s : S ≤ Q := by
      apply gen
      intro x hx y hy
      have e := c.jac _ _ j x (odd_mem p hx) y (odd_mem p hy) z hz
      rw [show (-1 : ℤ) + -1 + j + 5 = j+3 by omega,d2_apply,Pi.add_apply,Pi.add_apply,
        Pi.add_apply,cyclic,cyclic,zero _ _ hy,left _ hy,zero _ _ hx,zero _ _ hx,zero _ _ hy] at e
      change C ⁅x,y⁆ z ∈ (flag p).F (j+3)
      simp only [map_zero,LinearMap.zero_apply,zero_add,add_zero] at e
      exact e
    have o : O ≤ Q := by
      intro x hx
      change C x z ∈ (flag p).F (j+3)
      rw [left _ hx]; exact Submodule.zero_mem _
    have q := sup_le s o
    rw [p.co.sup_eq_top] at q
    exact fun x => q (show x ∈ (⊤ : Submodule k L) from trivial)
  have mid {j : ℤ} {x y : L} (hx : x ∈ (flag p).F (-1)) (hy : y ∈ (flag p).F j) :
      C x y ∈ (flag p).F (j+4) := by
    change x ∈ Y ⊔ O at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,LinearMap.add_apply,left v hv,add_zero]
    have a : u ∈ (flag p).F 0 := by change u ∈ Y ⊔ M; exact Submodule.mem_sup_left hu
    simpa only [zero_add] using c.ord 0 j u a y hy
  intro i j x hx y hy
  by_cases a : -1 = i
  · subst i; rw [show (-1 : ℤ)+j+5 = j+4 by omega]; exact mid hx hy
  by_cases b : -1 = j
  · subst j; rw [show i+ -1+5 = i+4 by omega,skew C c.rel.1 y x]; exact Submodule.neg_mem _ (mid hy hx)
  by_cases r : i ≤ -2
  · exact (flag p).anti (by omega : i+j+5 ≤ j+3) (low y hy x)
  by_cases s : j ≤ -2
  · rw [skew C c.rel.1 y x]
    exact Submodule.neg_mem _ ((flag p).anti (by omega : i+j+5 ≤ i+3) (low x hx y))
  have g := (flag p).anti (by omega : 3 ≤ i+j+4) (c.ord i j x hx y hy)
  rw [(flag p).hi] at g
  rw [show C x y = 0 from g]; exact Submodule.zero_mem _

end LieCharTwo.FourGauge
