import LieCharTwo.FilteredTorus

namespace LieCharTwo.TableOrder

open Module LinearMap Corrections FilteredOrder FilteredTorus FiveLayers

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  {A B D S O Y M U : Submodule k L} (p : Laws S O Y M U) (C : C2 k L)

local notation "f" => F O Y M U

def Pair (C : C2 k L) (A B D : Submodule k L) := ∀ x ∈ A, ∀ y ∈ B, C x y ∈ D

theorem widen {D' : Submodule k L} (h : Pair C A B D) (e : D ≤ D') : Pair C A B D' :=
  fun x hx y hy => e (h x hx y hy)

theorem join {A' : Submodule k L} (h : Pair C A B D) (e : Pair C A' B D) : Pair C (A ⊔ A') B D := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,LinearMap.add_apply]
  exact D.add_mem (h _ hu y hy) (e _ hv y hy)

include p in
theorem first (i j : ℤ) (s : Pair C S B (f (-2+j+1))) (o : Pair C O B (f (-1+j+1)))
    (y : Pair C Y B (f (0+j+1))) (m : Pair C M B (f (1+j+1))) (u : Pair C U B (f (2+j+1))) :
    Pair C (f i) B (f (i+j+1)) := by
  by_cases a : i ≤ -2
  · have e : f i = S ⊔ O := by rw [p.co.sup_eq_top,F,ite_eq_left a]
    rw [e]
    exact join C (widen C s (anti p (by omega))) (widen C o (anti p (by omega)))
  have b : i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i > 2 := by omega
  rcases b with rfl|rfl|rfl|rfl|b
  · exact join C (widen C y (anti p (by omega))) o
  · exact join C y (widen C m (anti p (by omega)))
  · exact join C m (widen C u (anti p (by omega)))
  · exact u
  have e : f i = ⊥ := by unfold F; split_ifs <;> first | rfl | omega
  rw [e]
  intro x hx v _
  rw [show x = 0 from hx,map_zero,LinearMap.zero_apply]
  exact Submodule.zero_mem _

variable (a : ∀ x, C x x = 0)

include a in
theorem swap (h : Pair C A B D) : Pair C B A D := by
  intro x hx y hy
  rw [skew C a y x]
  exact D.neg_mem (h y hy x hx)

include p a in
theorem second (i j : ℤ) (s : Pair C A S (f (i+ -2+1))) (o : Pair C A O (f (i+ -1+1)))
    (y : Pair C A Y (f (i+0+1))) (m : Pair C A M (f (i+1+1))) (u : Pair C A U (f (i+2+1))) :
    Pair C A (f j) (f (i+j+1)) := by
  rw [add_comm i j]
  rw [add_comm i] at s o y m u
  exact swap C a (first p C j i (swap C a s) (swap C a o) (swap C a y) (swap C a m) (swap C a u))

include p a in
theorem order (sy : Pair C S Y Y) (sm : Pair C S M M) (su : Pair C S U U)
    (oo : Pair C O O Y) (oy : Pair C O Y M) (om : Pair C O M U) (ou : Pair C O U ⊥)
    (yy : Pair C Y Y U) (ym : Pair C Y M ⊥) (yu : Pair C Y U ⊥)
    (mm : Pair C M M ⊥) (mu : Pair C M U ⊥) (uu : Pair C U U ⊥) : two (flag p) 1 C := by
  have t {X Z : Submodule k L} : Pair C X Z ⊤ := fun _ _ _ _ => trivial
  intro i j
  change Pair C (f i) (f j) _
  apply first p C i j
  · exact second p C a _ _ t t (widen C sy le_sup_left) (widen C sm le_sup_right) (widen C su le_sup_right)
  · exact second p C a _ _ t (widen C oo le_sup_left) (widen C oy le_sup_right) (widen C om le_sup_right) (widen C ou bot_le)
  · exact second p C a _ _ (widen C (swap C a sy) le_sup_left) (widen C (swap C a oy) le_sup_right)
      (widen C yy le_sup_right) (widen C ym bot_le) yu
  · exact second p C a _ _ (widen C (swap C a sm) le_sup_right) (widen C (swap C a om) le_sup_right)
      (widen C (swap C a ym) bot_le) mm mu
  · exact second p C a _ _ (widen C (swap C a su) le_sup_right) (widen C (swap C a ou) bot_le)
      (swap C a yu) (swap C a mu) uu

end LieCharTwo.TableOrder
