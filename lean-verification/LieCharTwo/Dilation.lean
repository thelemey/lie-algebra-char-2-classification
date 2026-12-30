import LieCharTwo.FilteredOrder

namespace LieCharTwo.Dilation

open Module LinearMap Corrections FilteredOrder

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {p : Flag k V} {c : k} {u : End k V}

def Leading (p : Flag k V) (c : k) (u : End k V) :=
  ∀ i, ∀ x ∈ p.F i, u x - c ^ i • x ∈ p.F (i+1)

variable (nc : c ≠ 0) (h : Leading p c u)

include nc h in
theorem reflect {x : V} {i : ℤ} (e : u x ∈ p.F i) : x ∈ p.F i := by
  have step (n : ℕ) (t : -2+(n : ℤ) ≤ i) : x ∈ p.F (-2+n) := by
    induction n with
    | zero => simp [p.lo]
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      apply (Submodule.smul_mem_iff _ (zpow_ne_zero (-2+(n : ℤ)) nc)).mp
      have g := (p.F (-2+n+1)).sub_mem (p.anti (by omega) e) (h _ _ (ih (by omega)))
      rwa [sub_sub_cancel] at g
  by_cases b : i ≤ -2
  · exact p.anti b (by rw [p.lo]; trivial)
  exact p.anti (by omega) (step (i+2).toNat (by omega))

include nc h in
theorem equiv [FiniteDimensional k V] : ∃ U : V ≃ₗ[k] V, U.toLinearMap = u := by
  have inj : Function.Injective u := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    rw [← p.hi]
    exact reflect nc h (by rw [mem_ker.mp hx]; exact Submodule.zero_mem _)
  exact ⟨LinearEquiv.ofBijective u ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,rfl⟩

include nc h in
theorem bracket {A D : C2 k V} (a : two p 0 A) (d : ∀ x y, u (D x y) = A (u x) (u y)) :
    two p 1 (D-A) := by
  intro i j x hx y hy
  have mem {m n : ℤ} {x y : V} (hx : x ∈ p.F m) (hy : y ∈ p.F n) : A x y ∈ p.F (m+n) := by
    simpa using a m n x hx y hy
  have uy : u y ∈ p.F j := by
    simpa using (p.F j).add_mem (p.anti (by omega : j ≤ j+1) (h j y hy)) ((p.F j).smul_mem (c^j) hy)
  have t := mem (h i x hx) uy
  rw [show i+1+j = i+j+1 by omega] at t
  have v := mem ((p.F i).smul_mem (c^i) hx) (h j y hy)
  rw [← add_assoc] at v
  have r := (p.F (i+j+1)).sub_mem ((p.F _).add_mem t v) (h _ _ (mem hx hy))
  apply reflect nc h
  simp only [map_sub,LinearMap.sub_apply,d]
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_smul,zpow_add₀ nc] at r
  rw [mul_comm (c^j)] at r
  convert r using 1
  abel

end LieCharTwo.Dilation
