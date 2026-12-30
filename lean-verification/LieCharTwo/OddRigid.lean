import LieCharTwo.OddAction

namespace LieCharTwo.OddRigid

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors OddAction

universe v
variable {k : Type*} {L : Type v} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} (p : Data G i N d t)
  (s : finrank k (range (N i)) = 4) (nj : j ≠ 0) (hj : G.χ j t = 0) (ha : G.χ a t = 1)

variable [IsAlgClosed k] (u : Compatible G N) (e : j+a = b) (f : j+b = a)

include p nj hj ha in
theorem rigid : SpinScalar.TrivialComm (gamma G e f) := by
  have n := nz G p ha
  have m := nz G p (odd G p hj ha e)
  have nd := SpecialForms.regular G p (pair G p nj hj ha) (fun h => zero_ne_one (h.2.symm.trans ha))
  refine SpinScalar.rigidity _ _ ?_ nd (G.dim _ nj) ?_ (weyl G e f)
  · intro x
    change G.χ a ⁅(x : L),(x : L)⁆ = 0
    rw [lie_self,map_zero]
  · rw [finrank_prod,G.dim _ n,G.dim _ m]

include p s nj hj ha u in
theorem action {x y : W j} (xy : form W G.χ j i (N j x) y = 1) (sx : G.sqr (N j x) = 0) :
    range (SpecialRanks.mul G e (N j x)) = range (N b) ∧
    ker (SpecialRanks.mul G e (N j x)) = range (N a) ∧ G.sqr (N j y) ≠ 0 := by
  have g : j+b = a := by rw [← e,← add_assoc,PencilSwitch.cancel,zero_add]
  exact apply_pair G p s nj hj ha u e g (rigid G p nj hj ha e g) xy sx

end LieCharTwo.OddRigid
