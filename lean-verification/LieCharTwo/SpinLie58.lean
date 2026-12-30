import LieCharTwo.SparseLie
import LieCharTwo.SpinJacobi58

namespace LieCharTwo.SpinLie58

open SparseEight SpinData58

theorem laws : SparseLie.Laws data :=
  ⟨SpinData58.symmetric,SpinData58.diagonal,SpinJacobi58.sorted⟩

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

@[instance_reducible] noncomputable def ring (hz : z^3 = z+1) : LieRing (I → k) :=
  SparseLie.ring z data hz laws

@[instance_reducible] noncomputable def algebra (hz : z^3 = z+1) :
    letI := ring z hz; LieAlgebra k (I → k) :=
  SparseLie.algebra z data hz laws

theorem bracket (x y : I → k) : letI := ring z hz; ⁅x,y⁆ = SparseEight.bracket z data x y := rfl

theorem basis (i j : I) : letI := ring z hz;
    ⁅(Pi.basisFun k I) i,(Pi.basisFun k I) j⁆ = vec z (cols data i j) := by
  rw [Pi.basisFun_apply,Pi.basisFun_apply]
  exact SparseEight.basis z data i j

theorem squares : letI := ring z hz;
    ∀ (i : I) (x : I → k), ⁅(Pi.basisFun k I) i,⁅(Pi.basisFun k I) i,x⁆⁆ =
      ⁅vec z (pack (SpinData58.squares i)),x⁆ :=
  SparseLie.squares z hz data laws SpinData58.squares SpinData58.inner

end LieCharTwo.SpinLie58
