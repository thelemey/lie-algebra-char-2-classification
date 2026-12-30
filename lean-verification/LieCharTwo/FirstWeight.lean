import LieCharTwo.FourCycle
import LieCharTwo.OddFiltration
import LieCharTwo.FilteredAction
import LieCharTwo.FilteredTorus
import LieCharTwo.GradedForm

namespace LieCharTwo.FirstWeight

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}

local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r


set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local notation "A" => (LieAlgebra.ad k L : C2 k L)
local notation "P" => flag (laws G p)

include p in
theorem hit (ha : a ≠ 0) : ∃ z ∈ W 0, G.χ a z = 1 := by
  rcases SpecialSizes.values G p.data.torus a with h|h
  · have g := (SpecialForms.even G p.data ha h).1
    let : Nontrivial (W i) := finrank_pos_iff.mp (by rw [G.dim i g.1]; decide : 0 < finrank k (W i))
    obtain ⟨v,nv⟩ := exists_ne (0 : W i)
    obtain ⟨u,e⟩ := CentralWitness.dual _ (p.data.nd a g) v nv
    exact ⟨_,PencilSwitch.same G v.property u.property,e⟩
  exact ⟨t,p.data.torus.1,h⟩

include p in
theorem recognize (e : ∀ z ∈ W 0, ⁅z,x⁆ = G.χ a z • x) : x ∈ W a := by
  have kill (b : I) (ne : b ≠ a) : proj p.internal b x = 0 := by
    obtain ⟨z,hz,g⟩ := hit G p (a := b+a) (fun h => ne (add_right_cancel (h.trans (PencilSwitch.cancel a).symm)))
    have n : G.χ b z ≠ G.χ a z := by
      intro q
      rw [G.add _ hz,q,PencilElimination.twice (k := k)] at g
      exact zero_ne_one g
    have m : proj p.internal b (G.χ a z • x) = G.χ a z • proj p.internal b x := by
      let := DirectSum.IsInternal.chooseDecomposition W p.internal
      dsimp only [WeightBlocks.proj]
      rw [DirectSum.decompose_smul]
      rfl
    have w := WeightBlocks.bracket (x := x) p.internal G hz b
    rw [add_zero,← lie_skew x z,← neg_one_smul k,PencilTable.minus,one_smul,e _ hz,m,
      Submodule.coe_smul_of_tower,← lie_skew (proj p.internal b x : L),← neg_one_smul k,
      PencilTable.minus,one_smul,G.act _ hz _ _ (proj p.internal b x).property] at w
    have r := sub_eq_zero.mpr w.symm
    rw [← sub_smul] at r
    exact Subtype.ext ((smul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr n))
  classical
  let := DirectSum.IsInternal.chooseDecomposition W p.internal
  rw [← DirectSum.sum_support_decompose W x]
  apply Submodule.sum_mem
  intro b _
  by_cases ne : b = a
  · subst b; exact (proj p.internal a x).property
  change (proj p.internal b x : L) ∈ W a
  rw [kill b ne,Submodule.coe_zero]
  exact Submodule.zero_mem _

include p in
theorem linear {f : End k L} (hf : f ∈ unary (W 0) A) (hx : x ∈ W a) : f x ∈ W a := by
  apply recognize G p
  intro z hz
  have e : f ⁅z,x⁆ = ⁅z,f x⁆ := (hf z hz).2 x
  rw [← e,G.act _ hz _ _ hx,map_smul]

include p in
theorem bilinear {C : C2 k L} (hc : C ∈ binary (W 0) A) (hx : x ∈ W a) (hy : y ∈ W b) :
    C x y ∈ W (a+b) := by
  apply recognize G p
  intro z hz
  rw [G.add _ hz]
  exact FilteredAction.weight _ hc hz (G.act _ hz _ _ hx) (G.act _ hz _ _ hy)

include p in
theorem odd_top (hx : x ∈ W a) (ha : G.χ a t = 1) (g : x ∈ (flag (laws G p)).F 1) : x ∈ M₁ := by
  have m : x ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ hx,ha])
  change x ∈ M₁ ⊔ U₂ at g
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp g
  have z : v = 0 := (Submodule.disjoint_def.mp (laws G p).co.disjoint) _
    ((laws G p).ys ((laws G p).uy hv)) (by simpa using (O).sub_mem m ((laws G p).mo hu))
  rwa [z,add_zero]

include p in
theorem even_middle (hx : x ∈ W a) (ha : G.χ a t = 0) (g : x ∈ (flag (laws G p)).F 0) : x ∈ Y₀ := by
  have m : x ∈ S := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ hx,ha])
  change x ∈ Y₀ ⊔ M₁ at g
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp g
  have z : v = 0 := (Submodule.disjoint_def.mp (laws G p).co.disjoint) _
    (by simpa using (S).sub_mem m ((laws G p).ys hu)) ((laws G p).mo hv)
  rwa [z,add_zero]

variable {f : End k L} (hf : f ∈ unary (W 0) (fun x => LieAlgebra.ad k L x)) (o : one (flag (laws G p)) 2 f)

include hf o in
theorem odd_image (hx : x ∈ W a) (ha : G.χ a t = 1) : f x ∈ M₁ := by
  have m : x ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ hx,ha])
  have g := o _ _ (FourCycle.odd_mem (laws G p) m)
  rw [show (-1 : ℤ)+2 = 1 by decide] at g
  exact odd_top G p (linear G p hf hx) ha g

include hf o in
theorem even_image (hx : x ∈ W a) (ha : G.χ a t = 0) : f x ∈ Y₀ := by
  have g := o (-2) x (by rw [(P).lo]; trivial)
  rw [show (-2 : ℤ)+2 = 0 by decide] at g
  exact even_middle G p (linear G p hf hx) ha g

end LieCharTwo.FirstWeight
