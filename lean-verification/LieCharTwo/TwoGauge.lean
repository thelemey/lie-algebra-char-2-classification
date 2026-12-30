import LieCharTwo.TwoCycle

namespace LieCharTwo.TwoGauge

open Module LinearMap Corrections FilteredOrder RelativeMaps FiveLayers FilteredTorus TwoCycle

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U T : Submodule k L} (p : Laws S O Y M U) {C : C2 k L}

local notation "A" => (LieAlgebra.ad k L : C2 k L)

variable (c : Closed p T C) {f : End k L}

omit [CharP k 2] in
theorem order (ev : ∀ x ∈ S, f x ∈ Y) (od : ∀ x ∈ O, f x ∈ M)
    (mid : ∀ x ∈ Y, f x ∈ U) (pos : ∀ x ∈ M, f x = 0) (top : ∀ x ∈ U, f x = 0) :
    one (flag p) 2 f := by
  intro i x hx
  by_cases e : i ≤ -2
  · apply (flag p).anti (by omega : i+2 ≤ 0)
    have m : x ∈ S ⊔ O := by rw [p.co.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp m
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,ev _ hy,_,od _ hz,rfl⟩
  by_cases g : i = -1
  · subst i
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ O from hx)
    rw [map_add,add_comm (f y)]
    exact Submodule.mem_sup.mpr ⟨_,od _ hz,_,mid _ hy,rfl⟩
  by_cases h : i = 0
  · subst i
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ M from hx)
    rw [map_add,pos _ hz,add_zero]
    exact mid _ hy
  have t : x ∈ M ⊔ U := (flag p).anti (by omega : 1 ≤ i) hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add,pos _ hy,top _ hz,zero_add]; exact Submodule.zero_mem _

omit [CharP k 2] in
include c in
theorem correct (m : two (flag p) 0 A) (r : f ∈ unary T A) (a : one (flag p) 2 f) :
    Closed p T (C + d1 A f) := by
  have law := FilteredAction.law T
  refine ⟨(binary T A).add_mem c.rel (RelativeMaps.relative law _ r),?_,?_⟩
  · intro i j x hx y hy
    have a1 := m _ _ _ (a _ _ hx) y hy
    have a2 := m _ _ x hx _ (a _ _ hy)
    have a3 := a _ _ (m i j x hx y hy)
    rw [show i+2+j+0 = i+j+2 by omega] at a1
    rw [show i+(j+2)+0 = i+j+2 by omega] at a2
    rw [add_zero] at a3
    exact Submodule.add_mem _ (c.ord i j x hx y hy) (Submodule.sub_mem _ (Submodule.add_mem _ a1 a2) a3)
  have z : d2 A (d1 A f) = 0 := mem_ker.mp (complex _ law.jac (mem_range_self _ f))
  rw [map_add,z,add_zero]; exact c.jac

def Exact (p : Laws S O Y M U) (T : Submodule k L) (C : C2 k L) :=
  ∃ g ∈ unary T A, one (flag p) 2 g ∧ two (flag p) 3 (C + d1 A g)

omit [CharP k 2] in
theorem combine (r : f ∈ unary T A) (a : one (flag p) 2 f) (h : Exact p T (C + d1 A f)) : Exact p T C := by
  obtain ⟨g,b,u,v⟩ := h
  refine ⟨f+g,(unary T A).add_mem r b,fun i x hx => Submodule.add_mem _ (a i x hx) (u i x hx),?_⟩
  rwa [map_add,← add_assoc]

omit [CharP k 2] in
theorem exact_of_high (h : two (flag p) 3 C) : Exact p T C := by
  refine ⟨0,Submodule.zero_mem _,fun i x _ => ?_,?_⟩
  · exact Submodule.zero_mem _
  rwa [map_zero,add_zero]

end LieCharTwo.TwoGauge
