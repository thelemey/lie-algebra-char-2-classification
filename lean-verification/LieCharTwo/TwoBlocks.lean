import LieCharTwo.TwoCoords
import LieCharTwo.TwoGauge

namespace LieCharTwo.TwoBlocks

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords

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

local notation "A" => (LieAlgebra.ad k L : C2 k L)
local notation "s₁" => high G p q
local notation "x₁" => low G p q
local notation "Z₁" => Z G p q
local notation "V₁" => V G p q

noncomputable def total (F : I → End k L) : End k L :=
  (DirectSum.toModule k I L (fun j => F j ∘ₗ (W j).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) p.internal).symm.toLinearMap

theorem on_weight (F : I → End k L) (hx : x ∈ W a) : total G p F x = F a x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) p.internal
  have b : e.symm x = DirectSum.of (fun i => ↥(W i)) a ⟨x,hx⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W a ⟨x,hx⟩).symm
  unfold total
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,b]
  exact DirectSum.toModule_lof k (φ := fun j => F j ∘ₗ (W j).subtype) a ⟨x,hx⟩

variable (F : I → End k L)

theorem relative (z : ∀ x ∈ W 0, F 0 x = 0)
    (w : ∀ a, ∀ x ∈ W a, F a x ∈ W a) : total G p F ∈ unary (W 0) A := by
  intro u hu
  refine ⟨(on_weight G p F hu).trans (z u hu),?_⟩
  let D := (total G p F).comp (A u) - (A u).comp (total G p F)
  have g : (⨆ a, W a) ≤ ker D := by
    apply iSup_le
    intro a x hx
    apply mem_ker.mpr
    change total G p F ⁅u,x⁆ - ⁅u,total G p F x⁆ = 0
    rw [G.act _ hu _ _ hx,map_smul,on_weight G p F hx,G.act _ hu _ _ (w a x hx),sub_self]
  rw [((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp p.internal).2] at g
  exact fun x => sub_eq_zero.mp (show total G p F (A u x) - A u (total G p F x) = 0 from
    mem_ker.mp (g (show x ∈ (⊤ : Submodule k L) from trivial)))

theorem on_block {B : ∀ a, Submodule k (W a)} {P : I → Prop} {Q : Submodule k L}
    (m : ∀ a, P a → ∀ x ∈ W a, x ∈ block B P → F a x ∈ Q) :
    ∀ x ∈ block B P, total G p F x ∈ Q := by
  suffices block B P ≤ Q.comap (total G p F) from fun _ hx => this hx
  apply WeightBlocks.all
  intro a ha x hx
  change total G p F x ∈ Q
  rw [on_weight G p F x.property]
  exact m a ha _ x.property (WeightBlocks.inside ha x hx)

theorem order (ev : ∀ a, G.χ a t = 0 → ∀ x ∈ W a, F a x ∈ Y₀)
    (od : ∀ a, G.χ a t = 1 → ∀ x ∈ W a, F a x ∈ M₁)
    (mid : ∀ a, G.χ a t = 0 → ∀ x ∈ W a, x ∈ Y₀ → F a x ∈ U₂)
    (pos : ∀ a, G.χ a t = 1 → ∀ x ∈ W a, x ∈ M₁ → F a x = 0)
    (top : ∀ a, G.χ a t = 0 → ∀ x ∈ W a, x ∈ U₂ → F a x = 0) :
    one (flag (laws G p)) 2 (total G p F) := by
  apply TwoGauge.order (laws G p)
  · rw [(identify G p.internal p.data.torus).1,← WeightBlocks.full]
    exact on_block G p F fun a ha x hx _ => ev a ha x hx
  · rw [(identify G p.internal p.data.torus).2.1,← WeightBlocks.full]
    exact on_block G p F fun a ha x hx _ => od a (OddLayers.val G p ha) x hx
  · exact on_block G p F mid
  · exact on_block G p F (B := fun a => range (N a)) (P := fun a => G.χ a t ≠ 0) (Q := ⊥)
      fun a ha x hx => pos a (OddLayers.val G p ha) x hx
  · exact on_block G p F (B := fun a => k ∙ r a) (P := fun a => G.χ a t = 0) (Q := ⊥) top

/-- Choose the even and odd blocks separately, leaving the torus fixed. -/
theorem assemble (D : J G t → End k L) (R : I → End k L)
    (dw : ∀ j : J G t, ∀ x ∈ W j.val, D j x ∈ W j.val)
    (ev : ∀ j : J G t, ∀ x ∈ W j.val, D j x ∈ Y₀)
    (mid : ∀ j : J G t, ∀ x ∈ W j.val, x ∈ Y₀ → D j x ∈ U₂)
    (top : ∀ j : J G t, ∀ x ∈ W j.val, x ∈ U₂ → D j x = 0)
    (rw₁ : ∀ a, G.χ a t = 1 → ∀ x ∈ W a, R a x ∈ W a)
    (od : ∀ a, G.χ a t = 1 → ∀ x ∈ W a, R a x ∈ M₁)
    (pos : ∀ a, G.χ a t = 1 → ∀ x ∈ W a, x ∈ M₁ → R a x = 0) :
    ∃ f ∈ unary (W 0) A, one (flag (laws G p)) 2 f ∧
      (∀ j : J G t, ∀ x ∈ W j.val, f x = D j x) ∧ (∀ a, G.χ a t = 1 → ∀ x ∈ W a, f x = R a x) := by
  classical
  let B : I → End k L := fun a =>
    if h : a ≠ 0 ∧ G.χ a t = 0 then D ⟨a,h⟩ else if G.χ a t = 1 then R a else 0
  have z : B 0 = 0 := by simp [B,SpecialSizes.zero G p.data.torus]
  have e (j : J G t) : B j.val = D j := by simp [B,j.property.1,j.property.2]
  have u (a : I) (ha : G.χ a t = 1) : B a = R a := by simp [B,ha]
  refine ⟨total G p B,relative G p B (by simp [z]) ?_,order G p B ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · intro a x hx
    rcases SpecialSizes.values G p.data.torus a with h|h
    · by_cases g : a = 0
      · subst a; simp [z]
      rw [show B a = D ⟨a,g,h⟩ from e ⟨a,g,h⟩]
      exact dw ⟨a,g,h⟩ x hx
    rw [u a h]; exact rw₁ a h x hx
  · intro a h x hx
    by_cases g : a = 0
    · subst a; simp [z]
    rw [show B a = D ⟨a,g,h⟩ from e ⟨a,g,h⟩]; exact ev ⟨a,g,h⟩ x hx
  · intro a h x hx; rw [u a h]; exact od a h x hx
  · intro a h x hx hy
    by_cases g : a = 0
    · subst a; simp [z]
    rw [show B a = D ⟨a,g,h⟩ from e ⟨a,g,h⟩]; exact mid ⟨a,g,h⟩ x hx hy
  · intro a h x hx hy; rw [u a h]; exact pos a h x hx hy
  · intro a h x hx hy
    by_cases g : a = 0
    · subst a; simp [z]
    rw [show B a = D ⟨a,g,h⟩ from e ⟨a,g,h⟩]; exact top ⟨a,g,h⟩ x hx hy
  · intro j x hx; rw [on_weight G p B hx,e]
  intro a h x hx; rw [on_weight G p B hx,u a h]

end LieCharTwo.TwoBlocks
