import LieCharTwo.BasisJacobi
import LieCharTwo.SparseEight

namespace LieCharTwo.SparseLie

open SparseEight PackedEight

structure Laws (T : Data) : Prop where
  symmetric : ∀ i j, SparseEight.read T i j = SparseEight.read T j i
  diagonal : ∀ i, cols T i i = (0,0,0)
  jacobi : ∀ i j l : I, i < j → j < l → cyclic T i j l = (0,0,0)

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)
  (T : Data) (a : Laws T)

local notation "b" => Pi.basisFun k I
local notation "B" => SparseEight.bracket z T

omit [CharP k 2] in
include a in
theorem sym (i j : I) : B (b i) (b j) = B (b j) (b i) := by
  rw [Pi.basisFun_apply,Pi.basisFun_apply,basis,basis,cols,cols,a.symmetric]

omit [CharP k 2] in
include a in
theorem diag (i : I) : B (b i) (b i) = 0 := by
  rw [Pi.basisFun_apply,basis,a.diagonal,SparseEight.zero]

include hz a in
theorem sorted (i j l : I) (h : i < j) (g : j < l) : BasisJacobi.cyc B (b i) (b j) (b l) = 0 := by
  rw [Pi.basisFun_apply,Pi.basisFun_apply,Pi.basisFun_apply]
  exact SparseEight.jacobi z hz T i j l (a.jacobi i j l h g)

@[instance_reducible] noncomputable def ring (hz : z^3 = z+1) (a : Laws T) : LieRing (I → k) :=
  BasisJacobi.ring b B (sym z T a) (diag z T a) (sorted z hz T a)

@[instance_reducible] noncomputable def algebra (hz : z^3 = z+1) (a : Laws T) :
    letI := ring z T hz a; LieAlgebra k (I → k) :=
  BasisJacobi.algebra b B (sym z T a) (diag z T a) (sorted z hz T a)

theorem realize (x y : I → k) : letI := ring z T hz a; ⁅x,y⁆ = B x y := rfl

theorem squares (s : I → Row) (hs : ∀ i j, twice T i i j = run (s i) (fun u => cols T u j)) :
    letI := ring z T hz a
    ∀ (i : I) (x : I → k), ⁅b i,⁅b i,x⁆⁆ = ⁅vec z (pack (s i)),x⁆ := by
  intro i x
  rw [Pi.basisFun_apply]
  exact SparseEight.square z hz T i (s i) (hs i) x

end LieCharTwo.SparseLie
