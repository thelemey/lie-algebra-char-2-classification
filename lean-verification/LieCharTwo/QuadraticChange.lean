import LieCharTwo.BasisJacobi
import LieCharTwo.PencilElimination

namespace LieCharTwo.QuadraticChange

open Module LinearMap

variable {k L I : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  (b : Basis I k L) (D R : End k L)

structure Laws : Prop where
  dd : ∀ i, D (D (b i)) = 0
  dr : ∀ i, D (R (b i)) = 0
  rd : ∀ i, R (D (b i)) = 0
  rr : ∀ i, R (R (b i)) = 0
  first : ∀ i j, D ⁅b i,b j⁆ = ⁅D (b i),b j⁆ + ⁅b i,D (b j)⁆
  second : ∀ i j, R ⁅b i,b j⁆ = ⁅R (b i),b j⁆ + ⁅b i,R (b j)⁆ + ⁅D (b i),D (b j)⁆
  third : ∀ i j, ⁅R (b i),D (b j)⁆ + ⁅D (b i),R (b j)⁆ = 0
  last : ∀ i j, ⁅R (b i),R (b j)⁆ = 0

def move (c : k) : End k L := 1 + c • D + c^2 • R

theorem formula (c : k) (x : L) : move D R c x = x + c • D x + c^2 • R x := rfl

variable (h : Laws b D R) (c : k)

include h in
theorem inverse : Function.Involutive (move D R c) := by
  have t : (move D R c).comp (move D R c) = (1 : End k L) := by
    apply b.ext
    intro i
    simp only [comp_apply,formula,map_add,map_smul,h.dd,h.dr,h.rd,h.rr,smul_zero,add_zero,one_apply_eq_self]
    calc
      _ = b i + ((c • D (b i) + c • D (b i)) + (c^2 • R (b i) + c^2 • R (b i))) := by ac_rfl
      _ = _ := by rw [PencilElimination.twice (k := k),PencilElimination.twice (k := k),zero_add,add_zero]
  exact fun x => LinearMap.congr_fun t x

include h in
theorem preserves (i j : I) :
    move D R c ⁅b i,b j⁆ = ⁅move D R c (b i),move D R c (b j)⁆ := by
  simp only [formula,h.first,h.second,add_lie,lie_add,smul_lie,lie_smul,h.last,smul_zero,add_zero]
  linear_combination (norm := module) -(c^3) • h.third i j

include h in
theorem auto : ∃ U : L ≃ₗ⁅k⁆ L, ∀ x, U x = x + c • D x + c^2 • R x := by
  let F := move D R c
  have g : ∀ x y, F ⁅x,y⁆ = ⁅F x,F y⁆ := by
    intro x y
    refine BasisJacobi.extend b (P := fun v => F ⁅v,y⁆ = ⁅F v,F y⁆) ?_ (by simp) ?_ ?_ x
    · intro i
      refine BasisJacobi.extend b (P := fun v => F ⁅b i,v⁆ = ⁅F (b i),F v⁆)
        (preserves b D R h c i) (by simp) ?_ ?_ y
      · intro u v m n; rw [lie_add,map_add,m,n,map_add,lie_add]
      intro a u m; rw [lie_smul,map_smul,m,map_smul,lie_smul]
    · intro u v m n; rw [add_lie,map_add,m,n,map_add,add_lie]
    intro a u m; rw [smul_lie,map_smul,m,map_smul,smul_lie]
  let E := LinearEquiv.ofBijective F (inverse b D R h c).bijective
  exact ⟨{ E with map_lie' := by intros; apply g },fun x => formula D R c x⟩

end LieCharTwo.QuadraticChange
