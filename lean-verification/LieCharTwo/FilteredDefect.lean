import LieCharTwo.Corrections

namespace LieCharTwo.FilteredDefect

open Module LinearMap Corrections

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (A B : C2 k V) (u : End k V)

/-- The error in the proposed map from A to B. -/
def defect : C2 k V :=
  LinearMap.mk₂ k (fun x y => B (u x) (u y) - u (A x y))
    (by intros; simp; abel) (by intros; simp [smul_sub])
    (by intros; simp; abel) (by intros; simp [smul_sub])

theorem eval (x y : V) : defect A B u x y = B (u x) (u y) - u (A x y) := rfl

theorem change (f : End k V) (x y : V) :
    defect A B (u+f) x y = defect A B u x y +
      (B (f x) (u y) + B (u x) (f y) - f (A x y)) + B (f x) (f y) := by
  simp only [eval,LinearMap.add_apply,map_add]; abel

def cycle (x y z : V) := B (defect A B u x y) (u z) + defect A B u (A x y) z

theorem identity (ja : insertions A A = 0) (jb : insertions B B = 0) (x y z : V) :
    cycle A B u x y z + cycle A B u y z x + cycle A B u z x y = 0 := by
  calc
    _ = insertions B B (u x) (u y) (u z) - u (insertions A A x y z) := by
      simp only [cycle,eval,cyclic,map_sub,LinearMap.sub_apply,map_add]; abel
    _ = _ := by rw [jb,ja]; simp

theorem bijective [FiniteDimensional k V] (F : ℤ → Submodule k V) (lo : F (-2) = ⊤)
    (hi : F 3 = ⊥) (inc : ∀ i, ∀ x ∈ F i, u x - x ∈ F (i+1)) : Function.Bijective u := by
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    have step {i : ℤ} (h : x ∈ F i) : x ∈ F (i+1) := by
      simpa only [e,zero_sub,Submodule.neg_mem_iff] using inc i x h
    have a : x ∈ F (-2) := by rw [lo]; trivial
    have b : x ∈ F 3 := step (step (step (step (step a))))
    rw [hi] at b; exact b
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

end LieCharTwo.FilteredDefect
