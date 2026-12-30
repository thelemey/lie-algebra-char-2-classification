import LieCharTwo.PlaneBits
import LieCharTwo.BasisJacobi

namespace LieCharTwo.PlaneLie

open Module PlaneData PlaneBits

set_option maxHeartbeats 30000000

theorem symmetry : ∀ i j, br i j = br j i := by decide +kernel
theorem diagonal : ∀ i, br i i = 26 := by decide +kernel
theorem jacobi : ∀ i j l : I, i < j → j < l → PlaneData.cyc i j l = 0 := by decide +kernel
theorem square : ∀ i j, nested i i j = run (tor i) (fun u => mask (br u j)) := by decide +kernel

variable (k : Type*) [Field k] [CharP k 2]

theorem sym (i j : I) : bracket k (e k i) (e k j) = bracket k (e k j) (e k i) := by
  rw [basis,basis,symmetry i j]

theorem diag (i : I) : bracket k (e k i) (e k i) = 0 := by
  rw [basis,diagonal,show mask 26 = 0 by rfl,zero]

theorem sorted (i j l : I) (h : i < j) (g : j < l) :
    BasisJacobi.cyc (bracket k) (e k i) (e k j) (e k l) = 0 := by
  rw [BasisJacobi.cyc,triple,triple,triple,← sum,← sum]
  exact (congrArg (vec k) (jacobi i j l h g)).trans (zero k)

@[instance_reducible] noncomputable def ring : LieRing (I → k) :=
  BasisJacobi.ring (e k) (bracket k) (sym k) (diag k) (sorted k)

@[instance_reducible] noncomputable def algebra :
    letI := ring k; LieAlgebra k (I → k) :=
  BasisJacobi.algebra (e k) (bracket k) (sym k) (diag k) (sorted k)

theorem table (i j : I) : letI := ring k; ⁅e k i,e k j⁆ = vec k (mask (br i j)) :=
  basis k i j

theorem squares (i : I) (w : I → k) :
    letI := ring k; ⁅e k i,⁅e k i,w⁆⁆ = ⁅vec k (mask (tor i)),w⁆ := by
  letI := ring k
  letI := algebra k
  refine BasisJacobi.extend (e k) (P := fun y => ⁅e k i,⁅e k i,y⁆⁆ = ⁅vec k (mask (tor i)),y⁆)
    ?_ (by simp) ?_ ?_ w
  · intro j
    exact (triple k i i j).trans ((congrArg (vec k) (square i j)).trans
      (act k ((bracket k).flip (e k j)) (fun u => mask (br u j)) (fun u => basis k u j) (tor i)).symm)
  · intro x y a b; rw [lie_add,lie_add,lie_add,a,b]
  intro c x h; rw [lie_smul,lie_smul,lie_smul,h]

end LieCharTwo.PlaneLie
