import LieCharTwo.TripleSpan

namespace LieCharTwo.TripleLie

open Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  (D : V →ₗ[k] V →ₗ[k] End k V)

open TripleSpan

variable (p : Laws D)

def bracket (p : Laws D) (x y : S D × V) : S D × V :=
  (⟨⁅x.1.val,y.1.val⁆ + D x.2 y.2,(S D).add_mem (closed D p x.1.property y.1.property) (mem D _ _)⟩,
    x.1.val y.2 + y.1.val x.2)

theorem left (x y z : S D × V) : bracket D p (x+y) z = bracket D p x z + bracket D p y z := by
  apply Prod.ext
  · apply Subtype.ext
    change ⁅x.1.val+y.1.val,z.1.val⁆ + D (x.2+y.2) z.2 = _
    rw [add_lie,map_add,LinearMap.add_apply,add_add_add_comm] <;> rfl
  change (x.1.val+y.1.val) z.2 + z.1.val (x.2+y.2) = _
  rw [LinearMap.add_apply,map_add,add_add_add_comm] <;> rfl

theorem swap (x y : S D × V) : bracket D p x y = bracket D p y x := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg₂ (· + ·) (TripleSpan.flip x.1.val y.1.val) (TripleSpan.sym D p x.2 y.2)
  exact add_comm _ _

theorem alt (x : S D × V) : bracket D p x x = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    change ⁅x.1.val,x.1.val⁆ + D x.2 x.2 = 0
    rw [lie_self,p.alt,add_zero]
  exact PencilElimination.twice (k := k) _

theorem jacobi (x y z : S D × V) :
    bracket D p x (bracket D p y z) =
    bracket D p (bracket D p x y) z + bracket D p y (bracket D p x z) :=
  Prod.ext (Subtype.ext (even D p x.1 y.1 z.1 x.2 y.2 z.2)) (odd D p x.1.val y.1.val z.1.val x.2 y.2 z.2)

@[instance_reducible] def ring (p : Laws D) : LieRing (S D × V) where
  bracket := bracket D p
  add_lie := left D p
  lie_add x y z := by
    change bracket D p x (y+z) = bracket D p x y + bracket D p x z
    rw [swap D p x (y+z),left,swap D p y x,swap D p z x]
  lie_self := alt D p
  leibniz_lie := jacobi D p

theorem scale (c : k) (x y : S D × V) : bracket D p x (c • y) = c • bracket D p x y := by
  apply Prod.ext
  · apply Subtype.ext
    change ⁅x.1.val,c • y.1.val⁆ + D x.2 (c • y.2) = c • (⁅x.1.val,y.1.val⁆ + D x.2 y.2)
    rw [lie_smul,map_smul,smul_add]
  change x.1.val (c • y.2) + (c • y.1.val) x.2 = c • (x.1.val y.2 + y.1.val x.2)
  rw [map_smul,LinearMap.smul_apply,smul_add]

@[instance_reducible] def algebra (p : Laws D) :
    letI := ring D p; LieAlgebra k (S D × V) :=
  let m := (inferInstance : Module k (S D × V))
  letI := ring D p
  { toModule := m, lie_smul := scale D p }

end LieCharTwo.TripleLie
