import LieCharTwo.OddPolar
import LieCharTwo.TorusChart

namespace LieCharTwo.ChartPlanes

open Module SparsePairs BracketPlanes TorusChart
open PairMinor (F)

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  (z : k) (hz : z^3 = z+1) (b : Basis Idx k L) (a : A) (g : Block)

def Table : Prop := ∀ i j, ⁅root b a i,root b a j⁆ = ∑ r : J, vector z g (i,j) r • tor b r

include hz in
theorem plane (br : Table z b a g) (h : ∀ i, gram (g i) a = (0,0,0))
    {p q : F × F} {r s : J} (e : Test g p q r s) : finrank k (OddPolar.image (space b a)) = 2 := by
  rw [space,OddPolar.span]
  exact dimension z hz a g h e (tor b) (b.linearIndependent.comp Sum.inl Sum.inl_injective) (root b a) br

omit [CharP k 2] in
theorem coordinate (br : Table z b a g) (i j : F) (s : J) :
    b.repr ⁅root b a i,root b a j⁆ (.inl s) = vector z g (i,j) s := by
  rw [br i j]
  fin_cases s <;> simp [tor,J,Fin.sum_univ_succ]

noncomputable def polar : Matrix F F k := Matrix.of fun i j =>
  b.repr ⁅root b a i,root b a j⁆ (.inl 0) + z⁻¹ * b.repr ⁅root b a i,root b a j⁆ (.inl 1)

include hz in
theorem four (br : Table z b a g)
    (h : ∀ i j, OddPolar.polar g i j = if i.val < 4 ∧ j = OddPolar.swap i then 5 else 0) :
    (polar z b a).rank = 4 := by
  have e : polar z b a = OddPolar.form z g := by
    ext i j
    simp only [polar,OddPolar.form,Matrix.of_apply,coordinate z b a g br]
  rw [e,OddPolar.rank z hz g h]

end LieCharTwo.ChartPlanes
