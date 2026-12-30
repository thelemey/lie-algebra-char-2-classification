import LieCharTwo.FilteredLift

namespace LieCharTwo.FilteredSix

open Module LinearMap Corrections FilteredOrder FilteredLift

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {p : Flag k V} {A μ C : C2 k V}

def Faithful (p : Flag k V) (A : C2 k V) :=
  ∀ x ∈ p.F 2, (∀ y ∈ p.F (-1), A x y ∈ p.F 2) → x = 0

theorem transfer (v : Faithful p A) (a : two p 1 (A-μ)) : Faithful p μ := by
  intro x hx h
  apply v x hx
  intro y hy
  have t := a 2 (-1) x hx y hy
  rw [show (2 : ℤ) + -1 + 1 = 2 by decide] at t
  simpa only [LinearMap.sub_apply,sub_add_cancel] using (p.F 2).add_mem t (h y hy)

theorem zero (v : Faithful p μ) (o : two p 6 C) (h : three p 7 (d2 μ C)) : C = 0 := by
  have bot (x : V) : x ∈ p.F (-2) := by rw [p.lo]; trivial
  have top (x y : V) : C x y ∈ p.F 2 := by
    have g := o _ _ x (bot x) y (bot y)
    rwa [show (-2 : ℤ) + -2 + 6 = 2 by decide] at g
  ext x y
  apply v _ (top x y)
  intro z hz
  have a : C y z = 0 := by
    have g := o _ _ y (bot y) z hz
    rw [show (-2 : ℤ) + -1 + 6 = 3 by decide,p.hi] at g; exact g
  have b : C z x = 0 := by
    have g := o _ _ z hz x (bot x)
    rw [show (-1 : ℤ) + -2 + 6 = 3 by decide,p.hi] at g; exact g
  have g := h _ _ _ x (bot x) y (bot y) z hz
  rw [show (-2 : ℤ) + -2 + -1 + 7 = 2 by decide,d2_apply,Pi.add_apply,Pi.add_apply,
    Pi.add_apply,cyclic,cyclic,a,b,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
    add_zero,add_zero] at g
  exact ((p.F 2).add_mem_iff_left ((p.F 2).add_mem ((p.F 2).add_mem (top _ _) (top _ _)) (top _ _))).mp g

theorem exact_six (v : Faithful p μ) (R : Submodule k (End k V)) (S : Submodule k (C2 k V)) :
    ExactAt p μ R S 6 := by
  intro C _ o h
  have e := zero v o h
  refine ⟨0,R.zero_mem,?_,?_⟩
  · intro i x _; simp
  intro i j x hx y hy; simp [e]

end LieCharTwo.FilteredSix
