import LieCharTwo.FilteredTorus
import LieCharTwo.FilteredAction

namespace LieCharTwo.FourCycle

open Module LinearMap Corrections FilteredOrder RelativeMaps FiveLayers FilteredTorus

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {S O Y M U T : Submodule k L} (p : Laws S O Y M U) {C : C2 k L}

local notation "A" => LieAlgebra.ad k L

structure Closed (p : Laws S O Y M U) (T : Submodule k L) (C : C2 k L) : Prop where
  rel : C ∈ binary T A
  ord : two (flag p) 4 C
  jac : three (flag p) 5 (d2 A C)

variable (c : Closed p T C) {x y z : L}

omit [CharP k 2] in
theorem odd_mem (hx : x ∈ O) : x ∈ (flag p).F (-1) := by
  change x ∈ Y ⊔ O
  exact Submodule.mem_sup_right hx

omit [CharP k 2] in
include c in
theorem top (hx : x ∈ O) (hy : y ∈ O) : C x y ∈ U := by
  have g := c.ord (-1) (-1) x (odd_mem p hx) y (odd_mem p hy)
  rw [show (-1 : ℤ) + -1 + 4 = 2 by decide] at g; exact g

omit [CharP k 2] in
include c in
theorem vanish (hx : x ∈ Y ⊔ M) (hy : y ∈ O) : C x y = 0 := by
  have g := c.ord 0 (-1) x hx y (odd_mem p hy)
  rw [show (0 : ℤ) + -1 + 4 = 3 by decide,(flag p).hi] at g; exact g

omit [CharP k 2] in
include c in
theorem right (x : L) (hy : y ∈ M) : C x y = 0 := by
  have g := c.ord (-2) 1 x (by change x ∈ (⊤ : Submodule k L); trivial) y ((le_sup_left : M ≤ M ⊔ U) hy)
  rw [show (-2 : ℤ) + 1 + 4 = 3 by decide,(flag p).hi] at g; exact g

include c in
theorem triple {t : L} (ht : t ∈ T) (even : ∀ x ∈ S, ⁅t,x⁆ = 0) (odd : ∀ x ∈ O, ⁅t,x⁆ = x)
    (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) :
    ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y) = 0 := by
  have loop (x y z : L) (a : x ∈ O) (b : y ∈ O) (d : z ∈ O) :
      ⁅t,⁅C x y,z⁆⁆ = ⁅C x y,z⁆ ∧ ⁅t,C ⁅x,y⁆ z⁆ = C ⁅x,y⁆ z := by
    have g : ⁅t,⁅x,y⁆⁆ = 0 := by
      rw [leibniz_lie,odd x a,odd y b,← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
    constructor
    · rw [leibniz_lie,even _ (p.ys (p.uy (top p c a b))),zero_lie,odd z d,zero_add]
    have w : ⁅t,C ⁅x,y⁆ z⁆ = C ⁅t,⁅x,y⁆⁆ z + C ⁅x,y⁆ ⁅t,z⁆ := (c.rel.2 t ht).2 _ _
    rw [w,g,map_zero,LinearMap.zero_apply,zero_add,odd z d]
  have w := c.jac (-1) (-1) (-1) x (odd_mem p hx)
    y (odd_mem p hy) z (odd_mem p hz)
  rw [show (-1 : ℤ) + -1 + -1 + 5 = 2 by decide] at w
  have e := even _ (p.ys (p.uy w))
  change ⁅t,⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y)⁆ = 0 at e
  simpa only [lie_add,(loop _ _ _ hx hy hz).1,(loop _ _ _ hx hy hz).2,(loop _ _ _ hy hz hx).1,
    (loop _ _ _ hy hz hx).2,(loop _ _ _ hz hx hy).1,(loop _ _ _ hz hx hy).2] using e

omit [CharP k 2] in
include c in
theorem choose (z : L) (hz : z ∈ O) (faith : ∀ x ∈ U, ⁅x,z⁆ = 0 → x = 0) :
    ∃ f : End k L, (∀ x, f x ∈ U) ∧ (∀ x ∈ Y ⊔ O, f x = 0) ∧
      ∀ x ∈ S, ∀ u ∈ U, C x z + ⁅u,z⁆ = 0 → f x = u := by
  let J := (A z).comp U.subtype
  have inj : ker J = ⊥ := by
    rw [ker_eq_bot']
    intro x e
    apply Subtype.ext
    apply faith _ x.property
    change ⁅z,(x : L)⁆ = 0 at e
    rw [← lie_skew,e,neg_zero]
  obtain ⟨R,g⟩ := J.exists_leftInverse_of_injective inj
  let P := S.projection O p.co
  let f := U.subtype.comp (R.comp ((C.flip z).comp P))
  have s (x : L) (hx : x ∈ S) : P x = x := Submodule.projection_apply_left p.co ⟨x,hx⟩
  have o (x : L) (hx : x ∈ O) : P x = 0 := Submodule.projection_apply_right p.co ⟨x,hx⟩
  refine ⟨f,fun x => (R (C (P x) z)).property,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    change (R (C (P (y+v)) z) : L) = 0
    rw [map_add,s y (p.ys hy),o v hv,add_zero,vanish p c (Submodule.mem_sup_left hy) hz,
      map_zero,Submodule.coe_zero]
  intro x hx u hu e
  change (R (C (P x) z) : L) = u
  have t : C x z = J ⟨u,hu⟩ := by
    change C x z = ⁅z,u⁆
    rw [← lie_skew]; exact eq_neg_iff_add_eq_zero.mpr e
  rw [s x hx,t,← comp_apply,g,id_apply]

end LieCharTwo.FourCycle
