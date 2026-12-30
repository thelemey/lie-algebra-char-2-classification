import LieCharTwo.FilteredDefect

namespace LieCharTwo.FilteredOrder

open Module LinearMap Corrections FilteredDefect

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

structure Flag (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  F : ℤ → Submodule k V
  anti : Antitone F
  lo : F (-2) = ⊤
  hi : F 3 = ⊥

variable (p : Flag k V)

def one (n : ℤ) (u : End k V) := ∀ i, ∀ x ∈ p.F i, u x ∈ p.F (i+n)

def two (n : ℤ) (A : C2 k V) := ∀ i j, ∀ x ∈ p.F i, ∀ y ∈ p.F j, A x y ∈ p.F (i+j+n)

def three (n : ℤ) (c : V → V → V → V) := ∀ i j l, ∀ x ∈ p.F i, ∀ y ∈ p.F j,
  ∀ z ∈ p.F l, c x y z ∈ p.F (i+j+l+n)

variable {p} {μ A B : C2 k V} {u f : End k V} {n i j l : ℤ} {x y z : V}

theorem one.down {m : ℤ} (h : one p n f) (le : m ≤ n) : one p m f := by
  intro i x hx; exact p.anti (by omega : i+m ≤ i+n) (h i x hx)

theorem two.down {m : ℤ} (h : two p n A) (le : m ≤ n) : two p m A := by
  intro i j x hx y hy; exact p.anti (by omega : i+j+m ≤ i+j+n) (h i j x hx y hy)

theorem two.zero (h : two p 7 A) : A = 0 := by
  ext x y
  have t := h (-2) (-2) x (by rw [p.lo]; trivial) y (by rw [p.lo]; trivial)
  rw [show (-2 : ℤ) + -2 + 7 = 3 by decide,p.hi] at t; exact t

theorem cycle_error (a : two p 1 (A-μ)) (b : two p 1 (B-μ)) (m : two p 0 μ)
    (e : one p 1 (u-1)) (h : two p n (defect A B u))
    (hx : x ∈ p.F i) (hy : y ∈ p.F j) (hz : z ∈ p.F l) :
    cycle A B u x y z - (μ (defect A B u x y) z + defect A B u (μ x y) z) ∈ p.F (i+j+l+(n+1)) := by
  let S := p.F (i+j+l+(n+1))
  have t := h i j x hx y hy
  have ez : u z - z ∈ p.F (l+1) := e l z hz
  have uz : u z ∈ p.F l := by
    simpa using (p.F l).add_mem (p.anti (by omega : l ≤ l+1) ez) hz
  have t1 : (B-μ) (defect A B u x y) (u z) ∈ S := by
    unfold S; rw [show i+j+l+(n+1) = i+j+n+l+1 by omega]; exact b _ _ _ t _ uz
  have t2 : μ (defect A B u x y) (u z - z) ∈ S := by
    unfold S; rw [show i+j+l+(n+1) = i+j+n+(l+1)+0 by omega]; exact m _ _ _ t _ ez
  have t3 : defect A B u ((A-μ) x y) z ∈ S := by
    unfold S; rw [show i+j+l+(n+1) = i+j+1+l+n by omega]; exact h _ _ _ (a i j x hx y hy) _ hz
  have v := S.add_mem (S.add_mem t1 t2) t3
  simp only [LinearMap.sub_apply,map_sub] at v
  convert v using 1
  unfold cycle; abel

/-- In the first degree where u fails to intertwine the brackets, its error is closed. -/
theorem closed (ja : insertions A A = 0) (jb : insertions B B = 0)
    (a : two p 1 (A-μ)) (b : two p 1 (B-μ)) (m : two p 0 μ)
    (e : one p 1 (u-1)) (h : two p n (defect A B u)) : three p (n+1) (d2 μ (defect A B u)) := by
  intro i j l x hx y hy z hz
  have t := cycle_error a b m e h hx hy hz
  have t' := cycle_error a b m e h hy hz hx
  have t'' := cycle_error a b m e h hz hx hy
  rw [show j+l+i = i+j+l by omega] at t'
  rw [show l+i+j = i+j+l by omega] at t''
  let S := p.F (i+j+l+(n+1))
  have v := S.neg_mem (S.add_mem (S.add_mem t t') t'')
  convert v using 1
  rw [d2_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,cyclic,cyclic]
  have w := FilteredDefect.identity A B u ja jb x y z
  revert w
  generalize cycle A B u x y z = X, cycle A B u y z x = Y, cycle A B u z x y = Z
  intro w
  rw [eq_neg_of_add_eq_zero_right w]; abel

end LieCharTwo.FilteredOrder
