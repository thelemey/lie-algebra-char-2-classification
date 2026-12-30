import LieCharTwo.OddStabilizer

namespace LieCharTwo.OddBrackets

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors OddLine OddStabilizer

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} (p : Data G i N d t)
  (s : finrank k (range (N i)) = 4) (nj : j ≠ 0) (hj : G.χ j t = 0) (ha : G.χ a t = 1)


variable {x y : W j} (m : Mark G i j N t x y)

variable (u : Compatible G N)

include u in
theorem tor (z : W 0) : N 0 z = 0 := by
  apply Subtype.ext
  apply G.sep _ (N 0 z).property
  intro r
  by_cases e : r = 0
  · subst r
    have g := G.add _ (N 0 z).property 0 0
    rwa [zero_add,PencilElimination.twice (k := k)] at g
  let : Nontrivial (W r) := finrank_pos_iff.mp (by rw [G.dim _ e]; decide : 0 < finrank k (W r))
  obtain ⟨v,nv⟩ := exists_ne (0 : W r)
  have t (w : W 0) (v : W r) : SpecialRanks.mul G (zero_add r) w v = G.χ r w • v :=
    Subtype.ext (G.act _ w.property _ _ v.property)
  have h := u (zero_add r) z v
  rw [t,t,t,map_smul] at h
  exact (smul_eq_zero.mp (add_right_cancel (h.symm.trans (zero_add _).symm))).resolve_right nv

include u p in
theorem abelian (v w : W a) (hv : v ∈ range (N a)) (hw : w ∈ range (N a)) : ⁅(v : L),(w : L)⁆ = 0 := by
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨w,rfl⟩ := hw
  have t := u (PencilSwitch.cancel a) v (N a w)
  rw [tor G u,p.nil,map_zero,add_zero] at t
  exact congrArg Subtype.val t.symm

omit [FiniteDimensional k L] [CharP k 2] in
theorem transfer (e : j+a = b) (w : W j) (v : W a) (z : W b) :
    G.χ a ⁅(w : L),⁅(v : L),(z : L)⁆⁆ = form W G.χ b a (SpecialRanks.mul G e w v) z := by
  have t : ⁅(w : L),(z : L)⁆ ∈ W a := by
    have g := G.close _ _ _ w.property _ z.property
    rw [show j+b=a by rw [← e,← add_assoc,PencilSwitch.cancel,zero_add]] at g
    exact g
  rw [leibniz_lie,map_add,diag G v.property t,add_zero]
  rfl

include p m ha in
theorem mixed (e : j+a = b) (v : W a) (hv : v ∈ range (N a)) (z : W b) :
    SpecialRanks.mul G (show a+b = j by rw [← e,add_left_comm,PencilSwitch.cancel,add_zero]) v z ∈ Y G i (N j x) := by
  rw [Y,mem_ker,← common G p m.nonzero m.even ha]
  change G.χ a ⁅(N j x : L),⁅(v : L),(z : L)⁆⁆ = 0
  rw [transfer G e,mem_ker.mp (show v ∈ ker (SpecialRanks.mul G e (N j x)) by rw [(m.move ha e).2]; exact hv),
    map_zero,LinearMap.zero_apply]

include p ha m in
theorem orth : (form W G.χ j a).orthogonal (Y G i (N j x)) = k ∙ N j x := by
  let B := form W G.χ j a
  have ba : B.IsAlt := by
    intro v
    change G.χ a ⁅(v : L),(v : L)⁆ = 0
    rw [lie_self,map_zero]
  have nd := SpecialForms.regular G p (pair G p m.nonzero m.even ha) (fun h => zero_ne_one (h.2.symm.trans ha))
  have t := LinearMap.BilinForm.finrank_add_finrank_orthogonal ba.isRefl (Y G i (N j x))
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot nd,inf_bot_eq,finrank_bot,G.dim _ m.nonzero,dim G m] at t
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    intro v hv
    apply ba.isRefl.eq_iff.mp
    change form W G.χ j a (N j x) v = 0
    rw [common G p m.nonzero m.even ha]
    exact hv
  rw [finrank_span_singleton (OddLine.nonzero G m)]
  change finrank k (B.orthogonal (Y G i (N j x))) ≤ _
  omega

include u p m ha s in
theorem line (e : j+a = b) (v : W a) (hv : v ∈ range (N a)) (z : W b) (hz : z ∈ range (N b)) :
    SpecialRanks.mul G (show a+b = j by rw [← e,add_left_comm,PencilSwitch.cancel,add_zero]) v z ∈ k ∙ N j x := by
  rw [← orth G p ha m]
  intro w hw
  change G.χ a ⁅(w : L),⁅(v : L),(z : L)⁆⁆ = 0
  rw [transfer G e]
  change G.χ a ⁅(SpecialRanks.mul G e w v : L),(z : L)⁆ = 0
  rw [abelian G p u _ _ ((stable G p s ha m e w).mp hw _ hv) hz,map_zero]

include p m ha in
theorem duality (e : j+a = b) (v : W a) (hv : v ∈ range (N a)) (nv : v ≠ 0) :
    ∃ z ∈ range (N b), ⁅(v : L),(z : L)⁆ = (N j x : L) := by
  have nd := SpecialForms.regular G p (PencilTwist.flip (pair G p m.nonzero m.even ha))
    (fun h => zero_ne_one (h.1.symm.trans ha))
  obtain ⟨w,hw⟩ := CentralWitness.dual _ nd v nv
  refine ⟨SpecialRanks.mul G e (N j x) w,?_,?_⟩
  · rw [← (m.move ha e).1]; exact mem_range_self _ _
  have t := leibniz_lie (N j x : L) (v : L) (w : L)
  rw [(iff_zero G ha m).mpr hv,zero_lie,zero_add,← lie_skew,G.act _ (same G v.property w.property) _ _ (N j x).property,
    show G.χ j ⁅(v : L),(w : L)⁆ = 1 from hw,one_smul,neg_eq_of_add_eq_zero_left (PencilElimination.twice (k := k) _)] at t
  exact t.symm

end LieCharTwo.OddBrackets
