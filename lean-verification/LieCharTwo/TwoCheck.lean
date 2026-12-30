import LieCharTwo.TwoResidual
import LieCharTwo.LayerSpan
import LieCharTwo.TwoResult

namespace LieCharTwo.TwoCheck

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords SymplecticSix GradedRep GradedTable TwoRows TwoNormal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a : I} {t : L}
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

variable {C : C2 k L} (c : TwoCycle.Closed (laws G p) (W 0) C)
  (l m : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w)

local notation "β" => B G p q j
local notation "τ" => SymplecticFour.tau β f
local notation "π₁" => coord G p q



variable {s : J G t → I → k} (b : Scalar G p q j C s)
  {D : End k E} (hd : D ∈ operators β) (hy : Rep G p q l D y) (td : τ D = 1)
  (n : J G t) (e : n.val = m.val+l.val)


variable (z : ∀ l, ∀ a, G.χ a t = 1 → mat G p q l C a = 0)


include q in
theorem onM (f : End k L) (g : ∀ a, G.χ a t = 1 → ∀ u, f (Z₁ a u) = 0) : ∀ x ∈ M₁, f x = 0 := by
  suffices M₁ ≤ ker f from fun x hx => mem_ker.mp (this hx)
  apply WeightBlocks.all
  intro a ha x hx
  have v := OddLayers.val G p ha
  have y : (x : L) ∈ range (Z₁ a) := by
    rw [OddAtlas.onto G p q v]
    exact ⟨WeightBlocks.inside ha x hx,x.property⟩
  obtain ⟨u,e⟩ := y
  exact mem_ker.mpr ((congrArg f e.symm).trans (g a v u))

include c in
theorem ym (hx : x ∈ Y₀) (hy : y ∈ M₁) : C x y = 0 := by
  have g := c.ord 0 1 x (Submodule.mem_sup_left hx) y (Submodule.mem_sup_left hy)
  rw [show (0 : ℤ)+1+2 = 3 by decide,(flag (laws G p)).hi] at g
  exact g

variable (v : ∀ l : J G t, ∀ y ∈ Y₀, y ∈ W l.val → ∀ a, G.χ a t = 1 → ∀ u, C y (V₁ a u) = 0)

include h c v in
theorem yo (hx : x ∈ Y₀) (hy : y ∈ O) : C x y = 0 := by
  apply LayerSpan.onOdd G p h q (C x) (fun _ hz => ym G p c hx hz) _ y hy
  intro a ha u
  suffices Y₀ ≤ ker (C.flip (V₁ a u)) from mem_ker.mp (this hx)
  apply WeightBlocks.all
  intro j hj w hw
  apply mem_ker.mpr
  by_cases zero : j = 0
  · subst j; exact (c.rel.2 w w.property).1 _
  exact v ⟨j,zero,hj⟩ w (WeightBlocks.inside hj w hw) w.property _ ha _

include h c z in
theorem lowM (hy : y ∈ M₁) : C (x₁ m) y = 0 := by
  apply onM G p q (C (x₁ m)) _ y hy
  intro a ha u
  have hm := OddNeighbors.odd G p.data m.property.2 ha rfl
  have g := TwoEnds.exchange G p h q hm c m u
  rwa [← add_assoc,PencilSwitch.cancel,zero_add,z _ _ hm,LinearMap.zero_apply,map_zero] at g

include h c z v in
theorem reduced : TwoResult.Reduced S O Y₀ M₁ C := by
  have pos (x : L) (hx : x ∈ S) (y : L) (hy : y ∈ M₁) : C x y = 0 :=
    LayerSpan.onEven G p h q (C.flip y) (fun _ hz => ym G p c hz hy)
      (fun m => lowM G p h q c m z hy) x hx
  refine ⟨?_,fun _ hx _ hy => yo G p h q c v hx hy,pos⟩
  intro x hx y hy
  let R := (M₁).mkQ
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change R (C x y) = 0
  apply LayerSpan.onEven G p h q (R.comp (C.flip y)) _ _ x hx
  · intro u hu
    change R (C u y) = 0
    rw [yo G p h q c v hu hy,map_zero]
  intro m
  apply LayerSpan.onOdd G p h q (R.comp (C (x₁ m))) _ _ y hy
  · intro u hu
    change R (C (x₁ m) u) = 0
    rw [lowM G p h q c m z hu,map_zero]
  intro a ha u
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have d := residue G p h q m ha C c.rel u
  rwa [z _ _ ha,LinearMap.zero_apply,map_zero,sub_zero] at d

end LieCharTwo.TwoCheck
