import LieCharTwo.FilteredOrder

namespace LieCharTwo.FilteredLift

open Module LinearMap Corrections FilteredDefect FilteredOrder

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {p : Flag k V} {μ A B : C2 k V} {u f : End k V} {n i j : ℤ} {x y : V}

theorem order (b : two p 1 (B-μ)) (m : two p 0 μ) : two p 0 B := by
  intro i j x hx y hy
  have t := (p.F (i+j+0)).add_mem (b.down (by decide : (0 : ℤ) ≤ 1) i j x hx y hy) (m i j x hx y hy)
  simpa only [LinearMap.sub_apply,sub_add_cancel] using t

theorem improve (a : two p 1 (A-μ)) (b : two p 1 (B-μ)) (m : two p 0 μ)
    (e : one p 1 (u-1)) (pos : 1 ≤ n) (g : one p n f)
    (h : two p (n+1) (defect A B u + d1 μ f)) : two p (n+1) (defect A B (u+f)) := by
  intro i j x hx y hy
  let S := p.F (i+j+(n+1))
  have t := order b m
  have fx := g i x hx
  have fy := g j y hy
  have ex : u x - x ∈ p.F (i+1) := e i x hx
  have ey : u y - y ∈ p.F (j+1) := e j y hy
  have t1 : (B-μ) (f x) y ∈ S := by
    unfold S; rw [show i+j+(n+1) = i+n+j+1 by omega]; exact b _ _ _ fx _ hy
  have t2 : (B-μ) x (f y) ∈ S := by
    unfold S; rw [show i+j+(n+1) = i+(j+n)+1 by omega]; exact b _ _ _ hx _ fy
  have t3 : B (f x) (u y-y) ∈ S := by
    unfold S; rw [show i+j+(n+1) = i+n+(j+1)+0 by omega]; exact t _ _ _ fx _ ey
  have t4 : B (u x-x) (f y) ∈ S := by
    unfold S; rw [show i+j+(n+1) = i+1+(j+n)+0 by omega]; exact t _ _ _ ex _ fy
  have t5 : f ((A-μ) x y) ∈ S := by
    unfold S; rw [show i+j+(n+1) = i+j+1+n by omega]; exact g _ _ (a i j x hx y hy)
  have t6 : B (f x) (f y) ∈ S := by
    exact p.anti (by omega : i+j+(n+1) ≤ i+n+(j+n)+0) (t _ _ _ fx _ fy)
  have v := S.add_mem (h i j x hx y hy) (S.add_mem (S.add_mem t1 t2)
    (S.add_mem (S.add_mem t3 t4) (S.sub_mem t6 t5)))
  simp only [LinearMap.sub_apply,LinearMap.add_apply,map_sub,d1_apply] at v
  convert v using 1
  rw [FilteredDefect.change]; abel

variable (p μ) (R : Submodule k (End k V)) (S : Submodule k (C2 k V))

/-- Relative exactness in the associated graded complex at degree n. -/
def ExactAt (n : ℤ) := ∀ C ∈ S, two p n C → three p (n+1) (d2 μ C) →
  ∃ f ∈ R, one p n f ∧ two p (n+1) (C + d1 μ f)

def Approx (A B : C2 k V) (n : ℤ) := ∃ u : End k V, u-1 ∈ R ∧ one p 1 (u-1) ∧ two p n (defect A B u)

variable {p μ R S} (ja : insertions A A = 0) (jb : insertions B B = 0)
  (a : two p 1 (A-μ)) (b : two p 1 (B-μ)) (m : two p 0 μ)
  (rel : ∀ u : End k V, u-1 ∈ R → defect A B u ∈ S)

include ja jb a b m rel in
theorem step (ex : ExactAt p μ R S n) (pos : 1 ≤ n) (h : Approx p R A B n) :
    Approx p R A B (n+1) := by
  obtain ⟨u,r,e,t⟩ := h
  obtain ⟨f,s,g,d⟩ := ex _ (rel u r) t (closed ja jb a b m e t)
  refine ⟨u+f,?_,?_,improve a b m e pos g d⟩
  · rw [add_sub_right_comm]; exact R.add_mem r s
  rw [add_sub_right_comm]
  intro i x hx
  exact (p.F (i+1)).add_mem (e i x hx) (g.down pos i x hx)

include a b m in
theorem initial (f : End k V) (r : f ∈ R) (g : one p 2 f)
    (match2 : two p 3 (B-A + d1 μ f)) : Approx p R A B 3 := by
  have t : defect A B 1 = B-A := by ext x y; simp [eval]
  have e : one p 1 ((1 : End k V)-1) := by intro i x _; simp
  refine ⟨1+f,by simpa using r,?_,?_⟩
  · simpa using g.down (by decide : (1 : ℤ) ≤ 2)
  exact improve a b m e (by decide : (1 : ℤ) ≤ 2) g (by rw [t]; exact match2)

theorem skip (odd : ∀ C ∈ S, two p n C → two p (n+1) C) : ExactAt p μ R S n := by
  intro C h t _
  refine ⟨0,R.zero_mem,?_,by simpa using odd C h t⟩
  intro i x _; simp

include ja jb a b m rel in
theorem lift [FiniteDimensional k V] (init : Approx p R A B 3)
    (odd : ∀ n : ℤ, n = 3 ∨ n = 5 → ∀ C ∈ S, two p n C → two p (n+1) C)
    (four : ExactAt p μ R S 4) (six : ExactAt p μ R S 6) :
    ∃ U : V ≃ₗ[k] V, U.toLinearMap-1 ∈ R ∧ one p 1 (U.toLinearMap-1) ∧
      ∀ x y, U (A x y) = B (U x) (U y) := by
  have r4 := step ja jb a b m rel (skip (odd 3 (Or.inl rfl))) (by decide) init
  have r5 := step ja jb a b m rel four (by decide) r4
  have r6 := step ja jb a b m rel (skip (odd 5 (Or.inr rfl))) (by decide) r5
  obtain ⟨u,r,e,t⟩ := step ja jb a b m rel six (by decide) r6
  have v := FilteredDefect.bijective u p.F p.lo p.hi e
  refine ⟨LinearEquiv.ofBijective u v,r,e,fun x y => ?_⟩
  have z : defect A B u = 0 := two.zero t
  have w : defect A B u x y = 0 := by rw [z]; rfl
  exact (sub_eq_zero.mp w).symm

end LieCharTwo.FilteredLift
