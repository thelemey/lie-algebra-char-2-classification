import LieCharTwo.SparseLie
import LieCharTwo.ModelJacobi59

namespace LieCharTwo.ModelLie59

open SparseEight ModelData59

theorem laws : SparseLie.Laws data :=
  ⟨ModelData59.symmetric,ModelData59.diagonal,ModelJacobi59.sorted⟩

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
      ⁅vec z (pack (ModelData59.squares i)),x⁆ :=
  SparseLie.squares z hz data laws ModelData59.squares ModelData59.inner

end LieCharTwo.ModelLie59
