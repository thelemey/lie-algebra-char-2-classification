import LieCharTwo.GradedLabels
import LieCharTwo.OddFiltration
import LieCharTwo.FilteredAction
import LieCharTwo.FilteredTorus

namespace LieCharTwo.FourShift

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

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

variable (q : Atlas G p X) (j : J G t) (ha : G.χ a t = 1)

local notation "E" => range (N i)

include ha in
theorem oddV (u : E) : V G p q a u ∈ O :=
  SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q ha u),ha])

include p in
theorem tor : W 0 ≤ Y₀ := by
  intro v hv
  exact inside (j := 0) (SpecialSizes.zero G p.data.torus) ⟨v,hv⟩ (OddLayers.diagonal G p _)

theorem part (hx : x ∈ U₂) (l : I) (u : E) (ha : G.χ a t = 1) :
    ∃ c : k, (proj p.internal (l+a) ⁅x,V G p q a u⁆ : L) = Z G p q (l+a) (c • u) ∧
      (c = 0 → proj p.internal l x = 0) := by
  rw [WeightBlocks.bracket p.internal G (vwt G p q ha u)]
  obtain ⟨m,n⟩ := WeightBlocks.member p.internal hx l
  obtain ⟨d,e⟩ := Submodule.mem_span_singleton.mp m
  have trivialCase (g : proj p.internal l x = 0) :
      ∃ c : k, ⁅(proj p.internal l x : L),V G p q a u⁆ = Z G p q (l+a) (c • u) ∧
        (c = 0 → proj p.internal l x = 0) := ⟨0,by rw [g,Submodule.coe_zero,zero_lie,zero_smul,map_zero],fun _ => g⟩
  by_cases z : l = 0
  · subst l; exact trivialCase (by rw [← e,p.zero,smul_zero])
  by_cases b : G.χ l t = 0
  · let j : J G t := ⟨l,z,b⟩
    have g : (proj p.internal l x : L) = (d / q.c j) • high G p q j := by
      rw [← e,Submodule.coe_smul_of_tower,high,smul_smul,div_mul_cancel₀ _ (q.nz j)]
    refine ⟨d / q.c j,?_,fun w => Subtype.ext ?_⟩
    · rw [g,smul_lie,up G p q j ha,map_smul] <;> rfl
    simp only [g,w,zero_smul,Submodule.coe_zero]
  exact trivialCase (n b)

theorem coefficient (hx : x ∈ U₂) (l : I) (u : E) (ha : G.χ a t = 1) :
    ∃ c : k, (proj p.internal l ⁅x,V G p q a u⁆ : L) = Z G p q l (c • u) := by
  obtain ⟨c,e,_⟩ := part G p q hx (l+a) u ha
  rw [add_assoc,PencilSwitch.cancel,add_zero] at e
  exact ⟨c,e⟩

theorem isolate {z : L} {u v w : E} (hx : x ∈ U₂) (hy : y ∈ U₂) (hz : z ∈ U₂)
    (ha : G.χ a t = 1) (hb : G.χ b t = 1) (nw : w ∉ (k ∙ u ⊔ k ∙ v : Submodule k E))
    (e : ⁅x,V G p q a w⁆ + ⁅y,V G p q a u⁆ + ⁅z,V G p q b v⁆ = 0) : x = 0 := by
  have kill (l : I) : proj p.internal l x = 0 := by
    obtain ⟨c,m,n⟩ := part G p q hx l w ha
    obtain ⟨d,g⟩ := coefficient G p q hy (l+a) u ha
    obtain ⟨f,r⟩ := coefficient G p q hz (l+a) v hb
    have h := congrArg (fun x => (proj p.internal (l+a) x : L)) e
    try dsimp only at h
    rw [WeightBlocks.add,WeightBlocks.add,Submodule.coe_add,Submodule.coe_add,
      m,g,r,WeightBlocks.zero,Submodule.coe_zero,← map_add,← map_add] at h
    have t := (OddAtlas.inj G p q (l+a)) (h.trans (map_zero (Z G p q (l+a))).symm)
    apply n
    by_contra nc
    apply nw
    apply (Submodule.smul_mem_iff _ nc).mp
    rw [show c • w = -(d • u + f • v) by rw [add_assoc] at t; exact eq_neg_iff_add_eq_zero.mpr t]
    exact Submodule.neg_mem _ (Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self u),_,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),rfl⟩)
  classical
  let := DirectSum.IsInternal.chooseDecomposition W p.internal
  rw [← DirectSum.sum_support_decompose W x]
  exact Finset.sum_eq_zero fun j _ => congrArg Subtype.val (kill j)

theorem faithful (hx : x ∈ U₂) (ha : G.χ a t = 1) {w : E} (hw : w ≠ 0)
    (e : ⁅x,V G p q a w⁆ = 0) : x = 0 := by
  apply isolate (u := 0) (v := 0) G p q hx (Submodule.zero_mem _) (Submodule.zero_mem _) ha ha
  · simpa [Submodule.span_zero_singleton] using hw
  rw [e,zero_lie,zero_lie,add_zero,add_zero]

end LieCharTwo.FourShift
