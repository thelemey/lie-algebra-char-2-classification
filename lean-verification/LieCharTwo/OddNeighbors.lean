import LieCharTwo.SpinPair
import LieCharTwo.SpecialForms

namespace LieCharTwo.OddNeighbors

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} (p : Data G i N d t)
  (s : finrank k (range (N i)) = 4) (nj : j ≠ 0) (hj : G.χ j t = 0) (ha : G.χ a t = 1)

def Compatible (N : ∀ j, End k (W j)) : Prop :=
  ∀ {a b c : I} (e : a+b = c) (x : W a) (y : W b),
    N c (SpecialRanks.mul G e x y) = SpecialRanks.mul G e (N a x) y + SpecialRanks.mul G e x (N b y)

omit [FiniteDimensional k L] in
include p ha in
theorem nz : a ≠ 0 := by
  rintro rfl
  exact zero_ne_one ((SpecialSizes.zero G p.torus).symm.trans ha)

omit [FiniteDimensional k L] in
include p nj hj ha in
theorem pair : Pair j a := ⟨nj,nz G p ha,fun e => zero_ne_one (hj.symm.trans (e.symm ▸ ha))⟩

omit [FiniteDimensional k L] [CharP k 2] in
include p hj ha in
theorem odd (e : j+a = b) : G.χ b t = 1 := by rw [← e,G.add _ p.torus.1,hj,ha,zero_add]

include p s ha in
theorem image : finrank k (range (N a)) = 4 ∧ range (N a) = ker (N a) := by
  have r : finrank k (range (N a)) = 4 := by
    by_cases e : i = a
    · subst a; exact s
    rcases p.torus.2.2.2 a ⟨p.chart.hi,nz G p ha,e⟩ with u|u
    · exact (zero_ne_one (u.1.symm.trans ha)).elim
    exact u.2
  have h := (N a).finrank_range_add_finrank_ker
  rw [G.dim _ (nz G p ha),r] at h
  refine ⟨r,Submodule.eq_of_le_of_finrank_le ?_ (by omega)⟩
  rintro _ ⟨x,rfl⟩
  exact mem_ker.mpr (p.nil _ x)

omit [CharP k 2] [FiniteDimensional k L] in
include p nj hj in
theorem alt (x : W j) : form W G.χ j i (N j x) x = 0 := by
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ (even G p nj hj).1
  obtain ⟨c,nc,e⟩ := p.pencil _ _ g
  have u (r : I) : form W G.χ j r x x = 0 := by
    change G.χ r ⁅(x : L),(x : L)⁆ = 0
    rw [lie_self,map_zero]
  have t := e x x
  rw [u,u,mul_zero,zero_add] at t
  exact (mul_eq_zero.mp t.symm).resolve_left nc

include p nj hj ha in
theorem common (x y : W j) : form W G.χ j a (N j x) y = form W G.χ j i (N j x) y := by
  change G.χ a ⁅(N j x : L),(y : L)⁆ = _
  rw [(row G p nj hj (N j x) (p.nil _ _)).1 y,map_smul,ha,smul_eq_mul,mul_one]

include p nj hj in
theorem abelian (x y : W j) : ⁅(N j x : L),(N j y : L)⁆ = 0 := by
  rw [(row G p nj hj (N j x) (p.nil _ _)).1 (N j y),SpinPair.sym _ _ (alt G p nj hj),
    p.nil,map_zero,LinearMap.zero_apply,zero_smul]

include p nj hj in
theorem choose [IsAlgClosed k] : ∃ x y : W j, form W G.χ j i (N j x) y = 1 ∧ G.sqr (N j x) = 0 := by
  obtain ⟨ij,r⟩ := even G p nj hj
  let q := fun x : W j => G.χ i (G.sqr x)
  have add (x y : W j) : q (N j x + N j y) = q (N j x) + q (N j y) := by
    simp only [q,Submodule.coe_add,G.pol,abelian G p nj hj,add_zero,map_add]
  have scale (c : k) (x : W j) : q (c • x) = c^2 * q x := by
    simp only [q,Submodule.coe_smul_of_tower,G.scale,map_smul,smul_eq_mul]
  obtain ⟨x,y,e,h⟩ := SpinPair.choose _ _ (p.chart.nd j ij) (alt G p nj hj) r q add scale
  refine ⟨x,y,e,?_⟩
  rw [(row G p nj hj _ (p.nil j x)).2,show G.χ i (G.sqr (N j x)) = 0 from h,zero_smul]

end LieCharTwo.OddNeighbors
