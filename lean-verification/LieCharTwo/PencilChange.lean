import LieCharTwo.PencilAction

namespace LieCharTwo.PencilChange

open Module PencilAction

variable {k V W Z : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

/-- Transfer a nilpotent chain along a change of denominator. -/
theorem chain (P Q F : End k V) (s : k) (inj : Function.Injective F)
    (comm : ∀ x, F (Q x) = Q (F x)) (rel : ∀ x, F (Q x) = s • P x)
    (n : ℕ) (x : V) (h : (P^n) x = 0) : (Q^n) x = 0 := by
  have move (m : ℕ) (u : V) : F ((Q^m) u) = (Q^m) (F u) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,comm,ih]
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at h ⊢
    apply inj
    rw [move,rel,map_smul,ih _ h,smul_zero,map_zero]

/-- Fractional linear coordinates for a pencil. The denominator is injective,
so generalized eigenspaces are carried to those of the new coordinate. -/
theorem change (A B : End k V) {a b c d t u : k}
    (inj : Function.Injective (fun x : V => a • x + b • A x))
    (rel : ∀ x, a • B x + b • A (B x) = c • x + d • A x)
    (label : u*(a+b*t) = c+d*t) : A.maxGenEigenspace t ≤ B.maxGenEigenspace u := by
  let F : End k V := a • 1 + b • A
  have act (x : V) : F x = a • x + b • A x := rfl
  have move (x : V) : F (A x) = A (F x) := by simp [act]
  have ratio (x : V) : F (B x) = c • x + d • A x := rel x
  have fi : Function.Injective F := inj
  have comm (x : V) : F (B x) = B (F x) := by
    apply fi
    rw [ratio,ratio,map_add,map_smul,map_smul,move]
  intro x hx
  obtain ⟨n,_,hn⟩ := End.mem_genEigenspace.mp hx
  refine End.mem_genEigenspace.mpr ⟨n,le_top,LinearMap.mem_ker.mpr ?_⟩
  refine chain (A - t • 1) _ F (d-u*b) fi ?_ ?_ n x hn
  · intro y; simp [comm]
  · intro y
    have g : c = u*(a+b*t)-d*t := by linear_combination -label
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul]
    rw [ratio,act,g]
    module

theorem same (A B : End k V) {a b c d t u : k}
    (inj : Function.Injective (fun x : V => a • x + b • A x))
    (rel : ∀ x, a • B x + b • A (B x) = c • x + d • A x)
    (det : a*d-b*c ≠ 0) (label : u*(a+b*t) = c+d*t) :
    A.maxGenEigenspace t = B.maxGenEigenspace u := by
  have comm (x : V) : A (B x) = B (A x) := by
    apply inj
    change a • A (B x) + b • A (A (B x)) = a • B (A x) + b • A (B (A x))
    rw [rel (A x),← map_smul A a (B x),← map_smul A b (A (B x)),← map_add,rel,map_add,map_smul,map_smul]
  have split (x : V) : d • A x + (-b) • B (A x) = (-c) • x + a • B x := by
    rw [← comm,neg_smul,neg_smul]
    linear_combination (norm := abel) -rel x
  have elim (x : V) : a • (d • x + (-b) • B x) + b • A (d • x + (-b) • B x) = (a*d-b*c) • x := by
    rw [map_add,map_smul,map_smul]
    have g := congrArg (b • ·) (rel x)
    linear_combination (norm := module) -g
  apply le_antisymm (change A B inj rel label)
  refine change B A ?_ split ?_
  · intro x y he
    dsimp only at he
    apply smul_right_injective V det
    change (a*d-b*c) • x = (a*d-b*c) • y
    rw [← elim,← elim,he]
  · linear_combination -label

theorem pull {A : End k V} {t : k} {x : V} (h : A x - t • x ∈ A.maxGenEigenspace t) :
    x ∈ A.maxGenEigenspace t := by
  obtain ⟨m,_,hm⟩ := End.mem_genEigenspace.mp h
  refine End.mem_genEigenspace.mpr ⟨m+1,le_top,?_⟩
  rw [LinearMap.mem_ker,pow_succ,mul_apply_eq_comp]
  exact hm

/-- Mixed brackets preserve the sum of labels for arbitrary generalized vectors. -/
theorem graded {A : End k V} {B : End k W} {D : End k Z} (m : Mixed A B D)
    {t u : k} {x : V} {y : W} (hx : x ∈ A.maxGenEigenspace t) (hy : y ∈ B.maxGenEigenspace u) :
    m.mul x y ∈ D.maxGenEigenspace (t+u) := by
  obtain ⟨r,le1,hr⟩ := End.mem_genEigenspace.mp hx
  obtain ⟨s,le2,hs⟩ := End.mem_genEigenspace.mp hy
  rw [LinearMap.mem_ker] at hr hs
  clear hx hy le1 le2
  induction r generalizing x y s with
  | zero => simp at hr; simp [hr]
  | succ r ih =>
    induction s generalizing y with
    | zero => simp at hs; simp [hs]
    | succ s jh =>
      rw [pow_succ,mul_apply_eq_comp] at hr
      have g := ih hr _ hs
      rw [pow_succ,mul_apply_eq_comp] at hs
      have f := jh hs
      apply pull
      have eq : D (m.mul x y) - (t+u) • m.mul x y =
          m.mul ((A-t • 1) x) y + m.mul x ((B-u • 1) y) := by
        simp only [m.rule,add_smul,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
          map_sub,map_smul]
        abel
      rw [eq]
      exact Submodule.add_mem _ g f

/-- Coordinates of Jacobi projected to the two plane directions and the external one. -/
theorem derive {A : End k V} {B : End k W} {D : End k Z}
    (p : Pencil A) (q : Pencil B) (r : Pencil D)
    (f : V →ₗ[k] W →ₗ[k] Z) (g : W →ₗ[k] Z →ₗ[k] V) (h : Z →ₗ[k] V →ₗ[k] W)
    (first : ∀ x y z, p.form x (g y z) = r.form (f x y) z)
    (second : ∀ x y z, q.form y (h z x) = r.form (f x y) z)
    (external : ∀ x y z, r.form (f x y) (D z) = p.form (A x) (g y z) + q.form (B y) (h z x)) :
    ∀ x y, D (f x y) = f (A x) y + f x (B y) := by
  intro x y
  apply LinearMap.ker_eq_bot.mp r.nd.ker_eq_bot
  ext z
  rw [map_add,LinearMap.add_apply,r.adj,external,first,second]

/-- The nonzero-norm vector acts injectively on the entire neighboring weight. -/
theorem regular [IsAlgClosed k] [FiniteDimensional k V] {A : End k V} {B : End k W} {D : End k Z}
    (m : Mixed A B D) {t : k} (ht : A.HasEigenvalue t) :
    ∃ x ∈ A.maxGenEigenspace t, ∀ y, y ≠ 0 → m.mul x y ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := nonsingular m.p ht
  refine ⟨x,hx,fun y ny e => ?_⟩
  have t := m.square x y
  rw [e,map_zero] at t
  exact smul_ne_zero nx ny t.symm

end LieCharTwo.PencilChange
