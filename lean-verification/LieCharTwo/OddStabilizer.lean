import LieCharTwo.OddLine

namespace LieCharTwo.OddStabilizer

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors OddLine

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} (p : Data G i N d t)
  (s : finrank k (range (N i)) = 4) (nj : j ≠ 0) (hj : G.χ j t = 0) (ha : G.χ a t = 1)


variable {x y : W j} (m : Mark G i j N t x y)

def Y (G : Grading W) (i : I) (r : W j) : Submodule k (W j) := ker (form W G.χ j i r)

omit [CharP k 2] in
include m in
theorem dim : finrank k (Y G i (N j x)) = 7 := by
  have t := (form W G.χ j i (N j x)).finrank_range_add_finrank_ker
  have u : range (form W G.χ j i (N j x)) = ⊤ := by
    apply top_unique
    intro c _
    exact ⟨c • y,by rw [map_smul,m.dual,smul_eq_mul,mul_one]⟩
  rw [u,finrank_top,finrank_self,G.dim _ m.nonzero] at t
  unfold Y
  omega

include p m in
theorem mem (w : W j) : w ∈ Y G i (N j x) ↔ ⁅(N j x : L),(w : L)⁆ = 0 := by
  have nt : t ≠ 0 := by
    intro h
    have g := p.torus.2.1
    rw [h,map_zero] at g
    exact zero_ne_one g
  rw [Y,mem_ker,evaluate G p m,smul_eq_zero,or_iff_left nt]

omit [FiniteDimensional k L] in
include p m in
theorem contains : ker (N j) ≤ Y G i (N j x) := by
  intro w hw
  rw [Y,mem_ker,SpinPair.sym _ _ (alt G p m.nonzero m.even),mem_ker.mp hw,map_zero,LinearMap.zero_apply]

include p s ha m in
theorem stable (e : j+a = b) (w : W j) : w ∈ Y G i (N j x) ↔
    ∀ v ∈ range (N a), SpecialRanks.mul G e w v ∈ range (N b) := by
  have hb := odd G p m.even ha e
  constructor
  · intro h v hv
    apply (iff_zero G hb m).mp
    change ⁅(N j x : L),⁅(w : L),(v : L)⁆⁆ = 0
    rw [leibniz_lie,(mem G p m w).mp h,(iff_zero G ha m).mpr hv,zero_lie,lie_zero,add_zero]
  intro h
  have pos := (image G p s ha).1
  let : Nontrivial (range (N a)) := finrank_pos_iff.mp (by omega : 0 < finrank k (range (N a)))
  obtain ⟨⟨v,hv⟩,nv⟩ := exists_ne (0 : range (N a))
  have t := (iff_zero G hb m).mpr (h v hv)
  change ⁅(N j x : L),⁅(w : L),(v : L)⁆⁆ = 0 at t
  rw [leibniz_lie,(iff_zero G ha m).mpr hv,lie_zero,add_zero,evaluate G p m,smul_lie,
    G.act _ p.torus.1 _ _ v.property,ha,one_smul] at t
  exact mem_ker.mpr ((smul_eq_zero.mp t).resolve_right (fun g => nv (Subtype.ext (Subtype.ext g))))

include p m in
theorem perp : (form W G.χ j i).orthogonal (ker (N j)) = range (N j) := by
  obtain ⟨ij,_⟩ := even G p m.nonzero m.even
  let B := form W G.χ j i
  have ba : B.IsAlt := by
    intro v
    change G.χ i ⁅(v : L),(v : L)⁆ = 0
    rw [lie_self,map_zero]
  have t := LinearMap.BilinForm.finrank_add_finrank_orthogonal ba.isRefl (ker (N j))
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot (p.chart.nd j ij),inf_bot_eq,finrank_bot] at t
  have u := (N j).finrank_range_add_finrank_ker
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩ w hw
    apply ba.isRefl.eq_iff.mp
    change form W G.χ j i (N j v) w = 0
    rw [SpinPair.sym _ _ (alt G p m.nonzero m.even),mem_ker.mp hw,map_zero,LinearMap.zero_apply]
  change finrank k (B.orthogonal (ker (N j))) ≤ _
  omega

include p s ha m in
theorem kernel (e : j+a = b) (w : W j)
    (r : ∀ v ∈ range (N a), ⁅(w : L),(v : W a).val⁆ = 0)
    (q : ∀ v ∈ range (N b), ⁅(w : L),(v : W b).val⁆ = 0) : w ∈ k ∙ N j x := by
  have pos := (image G p s ha).1
  let : Nontrivial (range (N a)) := finrank_pos_iff.mp (by omega : 0 < finrank k (range (N a)))
  obtain ⟨⟨v,hv⟩,nv⟩ := exists_ne (0 : range (N a))
  have nv' : (v : L) ≠ 0 := fun g => nv (Subtype.ext (Subtype.ext g))
  have g : w ∈ range (N j) := by
    rw [← perp G p m]
    intro z hz
    have g := q _ ((stable G p s ha m e z).mp (contains G p m hz) v hv)
    change ⁅(w : L),⁅(z : L),(v : L)⁆⁆ = 0 at g
    have a := congrArg (fun u : L => ⁅u,(v : L)⁆) ((row G p m.nonzero m.even z hz).1 w)
    change ⁅⁅(z : L),(w : L)⁆,(v : L)⁆ = ⁅form W G.χ j i z w • t,(v : L)⁆ at a
    rw [lie_lie,r _ hv,g,lie_zero,sub_zero,smul_lie,G.act _ p.torus.1 _ _ v.property,ha,one_smul] at a
    exact (smul_eq_zero.mp a.symm).resolve_right nv'
  obtain ⟨u,rfl⟩ := g
  apply (singular G p m u).mp
  have a := (row G p m.nonzero m.even _ (p.nil j u)).2
  have z : ⁅G.sqr (N j u),(v : L)⁆ = 0 := by rw [G.restricted,r _ hv,lie_zero]
  rw [a,smul_lie,G.act _ p.torus.1 _ _ v.property,ha,one_smul] at z
  rw [a,(smul_eq_zero.mp z).resolve_right nv',zero_smul]

end LieCharTwo.OddStabilizer
