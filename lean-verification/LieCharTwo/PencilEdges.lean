import LieCharTwo.PencilVolume
import LieCharTwo.PencilCoefficients

namespace LieCharTwo.PencilEdges

open FanoDirections PencilTwist PencilTable PencilNormal PencilCoefficients

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l : I}

/-- The factor in PencilVolume.change_Z at the common weight i. -/
def u (i j l : I) := (p.β i j * p.β i l)⁻¹

/-- The three plane changes in the coefficient of [[x,y],z] after Jacobi. -/
def edges (i j l : I) := u p i j (j+l) + u p (i+j) i l + u p (i+j+l) l i

theorem left (i j l : I) : p.β (i+j) l = p.β i l + p.β j l := by
  rw [p.sym, p.add, p.sym l i, p.sym l j]

theorem evaluate (i j l : I) : edges p i j l = path (p.β i j) (p.β i l) (p.β j l) := by
  simp only [edges,u,path,left p,p.add,p.diag,p.sym j i,p.sym l i,zero_add,add_zero,one_div]

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
theorem pairs : ∀ i j l : I, PencilLabels.Free i j l →
    Pair i j ∧ Pair i l ∧ Pair j l ∧ Pair i (j+l) ∧ Pair j (i+l) ∧ Pair (i+j) l ∧ Pair (i+j) (i+l) := by
  unfold PencilLabels.Free Pair
  decide +kernel

theorem nonzero (g : PencilLabels.Free i j l) :
    p.β i j ≠ 0 ∧ p.β i l ≠ 0 ∧ p.β j l ≠ 0 ∧ p.β i j + p.β i l ≠ 0 ∧
    p.β i j + p.β j l ≠ 0 ∧ p.β i l + p.β j l ≠ 0 ∧ p.β i j + (p.β i l + p.β j l) ≠ 0 := by
  obtain ⟨ij,il,jl,ab,ac,bc,abc⟩ := pairs i j l g
  refine ⟨p.nz _ _ ij,p.nz _ _ il,p.nz _ _ jl,?_,?_,?_,?_⟩
  · rw [← p.add]; exact p.nz _ _ ab
  · rw [p.sym i j,← p.add]; exact p.nz _ _ ac
  · rw [← left p]; exact p.nz _ _ bc
  · have h := p.nz _ _ abc
    rwa [left,p.add,p.add,p.diag,zero_add,p.sym j i,add_left_comm] at h

theorem wrong_coefficient (g : PencilLabels.Free i j l) :
    edges p i l j ≠ PencilObstruction.eta (p.β i j) (p.β i l) (p.β j l) := by
  obtain ⟨_,b,c,ab,ac,bc,_⟩ := nonzero p g
  rw [evaluate,p.sym l j]
  exact mismatch b c ab ac bc

/-- Scalar equation obtained by comparing i and i+j before any simplification. -/
def relation (i j l : I) (x y : k) : Prop :=
  edges p (i+j) j l * edges p i j l * x = edges p (i+j) l j * edges p i l j * y

theorem read (i j l : I) (x y : k) :
    relation p i j l x y ↔ Compare (p.β i j) (p.β i l) (p.β j l) x y := by
  simp only [relation,evaluate,left,p.diag,add_zero,p.sym l j,Compare]

/-- The two tests from §5 are simultaneously consistent, including additivity. -/
theorem consistent (g : PencilLabels.Free i j l) {x : k} (nx : x ≠ 0) :
    ∃ y z : k, y ≠ 0 ∧ z ≠ 0 ∧ y+z = x ∧ relation p i j l x y ∧ relation p i j (i+l) x z := by
  obtain ⟨a,b,c,ab,ac,bc,abc⟩ := nonzero p g
  obtain ⟨y,z,ny,nz,add,f,h⟩ := compatible a b c ab ac bc abc nx
  refine ⟨y,z,ny,nz,add,(read p _ _ _ _ _).mpr f,?_⟩
  rw [read,p.add,p.diag,zero_add,p.add,p.sym j i,add_comm (p.β i j) (p.β j l)]
  exact h

open PencilVolume

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
theorem planes : ∀ i j l : I, PencilLabels.Free i j l →
    PencilLabels.Free i j (j+l) ∧ PencilLabels.Free (i+j) i l ∧ PencilLabels.Free (i+j+l) l i := by
  unfold PencilLabels.Free
  decide +kernel

/-- All three terms in edges are actual changes of the normalized Z of Note 206. -/
theorem changes (g : PencilLabels.Free i j l) :
    Z p i j = u p i j (j+l) • p.β i + Z p i (j+l) ∧
    Z p (i+j) i = u p (i+j) i l • p.β (i+j) + Z p (i+j) l ∧
    Z p (i+j+l) l = u p (i+j+l) l i • p.β (i+j+l) + Z p (i+j+l) i := by
  obtain ⟨a,b,c⟩ := planes i j l g
  exact ⟨change_Z p a,change_Z p b,change_Z p c⟩

end LieCharTwo.PencilEdges
