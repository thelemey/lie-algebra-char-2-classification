import LieCharTwo.TwoCheck
import LieCharTwo.TwoTrace

namespace LieCharTwo.TwoKernel

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords SymplecticSix GradedRep GradedTable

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

variable {C : C2 k L} (c : TwoCycle.Closed (laws G p) (W 0) C)
  (l m : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w)

local notation "β" => B G p q j
local notation "τ" => SymplecticFour.tau β f
local notation "π₁" => coord G p q

variable (v : TwoResult.Reduced (eig t (0 : k)) (eig t (1 : k)) (Y G i t r) (M G N t) C)

include c in
theorem om (hx : x ∈ O) (hy : y ∈ M₁) : C x y ∈ U₂ := by
  have g := c.ord (-1) 1 x (FourCycle.odd_mem (laws G p) hx) y (Submodule.mem_sup_left hy)
  rw [show (-1 : ℤ)+1+2 = 2 by decide] at g
  exact g

include c in
theorem oo (hx : x ∈ O) (hy : y ∈ O) : C x y ∈ Y₀ := by
  have v : ⁅t,C x y⁆ = C ⁅t,x⁆ y + C x ⁅t,y⁆ := (c.rel.2 t p.data.torus.1).2 x y
  have u : C x y ∈ S := SpecialSizes.mem.mpr (by
    rw [v,OddMoves.act hx,OddMoves.act hy,Transvections.twice (k := k),zero_smul])
  have g := c.ord (-1) (-1) x (FourCycle.odd_mem (laws G p) hx) y (FourCycle.odd_mem (laws G p) hy)
  rw [show (-1 : ℤ)+ -1+2 = 0 by decide] at g
  obtain ⟨l,hl,m,hm,e⟩ := Submodule.mem_sup.mp (show C x y ∈ Y₀ ⊔ M₁ from g)
  have z : m = 0 := Submodule.disjoint_def.mp (laws G p).co.disjoint _
    (by rw [← e] at u; simpa using (S).sub_mem u ((laws G p).ys hl)) ((laws G p).mo hm)
  rwa [← e,z,add_zero]

include c v in
theorem triple {z : L} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ M₁) :
    ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ = 0 :=
  TwoResult.triple _ c v hx hy hz (OddRelations.oo _ hx _ hy) (oo G p c hx hy)
    (om G p c hy hz) (by rw [TwoCycle.sym _ c]; exact om G p c hx hz)

include c ha in
theorem same (u w : E) : C (V₁ a u) (Z₁ a w) = 0 := by
  have g := FirstWeight.bilinear G p c.rel (vwt G p q ha u) (OddAtlas.wt G p q ha w)
  rw [PencilSwitch.cancel] at g
  exact TwoEnds.disjoint G p g (om G p c (oddV G p q ha u) (OddAtlas.mem G p q a w))

include h c ha T v in
theorem different (u w : E) : C (V₁ (l.val+a) u) (Z₁ a w) = 0 := by
  by_cases z : w = 0
  · simp [z]
  obtain ⟨x,g⟩ := GradedForm.dual G p h q j w z
  have hl := OddNeighbors.odd G p.data l.property.2 ha rfl
  have xo := oddV G p q ha x
  have yo := oddV G p q hl u
  have zo := OddAtlas.mem G p q a w
  have r := triple G p c v xo yo zo
  rw [TwoCycle.sym _ c (Z₁ a w) (V₁ a x),same G p q ha c,zero_lie,add_zero] at r
  have d := FirstWeight.bilinear G p c.rel (vwt G p q hl u) (OddAtlas.wt G p q ha w)
  rw [add_assoc,PencilSwitch.cancel,add_zero] at d
  obtain ⟨d₁,h₁⟩ := Submodule.mem_span_singleton.mp
    (WeightBlocks.member p.internal (om G p c yo zo) l.val).1
  have k₁ : C (V₁ (l.val+a) u) (Z₁ a w) = (d₁ / q.c l) • s₁ l := by
    rw [← WeightBlocks.self p.internal d,← h₁,Submodule.coe_smul_of_tower,high,smul_smul,div_mul_cancel₀ _ (q.nz l)]
  obtain ⟨p₁,p₂⟩ := TwoTrace.pair G p q ha c l x u
  obtain ⟨D,⟨t₁,t₂⟩,_⟩ := T.full l _ p₁ p₂
  rw [k₁,smul_lie,up G p q l ha,(T.odd _ D t₁ _ t₂ _ ha w).1,← map_smul,← map_add] at r
  have e := (OddAtlas.inj G p q (l.val+a)) (r.trans (map_zero (Z₁ (l.val+a))).symm)
  have s := congrArg (fun x => β x w) e
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,t₁ w,T.alt w,g,
    mul_zero,mul_one,zero_add,map_zero,LinearMap.zero_apply] at s
  rw [k₁,s,zero_smul]

include h c T v in
theorem vanish (hx : x ∈ O) (hy : y ∈ M₁) : C x y = 0 := by
  refine LayerSpan.onOdd G p h q (C.flip y) ?_ ?_ x hx
  · intro u hu
    have d := c.ord 1 1 u (Submodule.mem_sup_left hu) y (Submodule.mem_sup_left hy)
    have g := (flag (laws G p)).anti (by decide : (3 : ℤ) ≤ 1+1+2) d
    rw [(flag (laws G p)).hi] at g
    exact g
  intro b hb u
  apply TwoCheck.onM G p q (C (V₁ b u)) _ y hy
  intro a ha w
  by_cases z : a = b
  · subst b; exact same G p q ha c u w
  have n : b+a ≠ 0 := fun h => z (add_right_cancel ((PencilSwitch.cancel a).trans h.symm))
  let l : J G t := ⟨b+a,n,by rw [G.add _ p.data.torus.1,hb,ha,Transvections.twice (k := k)]⟩
  have e := different G p h q j ha c l T v u w
  change C (V₁ (b+a+a) u) (Z₁ a w) = 0 at e
  rwa [add_assoc,PencilSwitch.cancel,add_zero] at e

include h c T v in
theorem image (hx : x ∈ O) (hy : y ∈ O) : C x y ∈ U₂ := by
  apply (OddGlobal.kernel G p ((laws G p).ys (oo G p c hx hy))).mpr
  intro z hz
  have g := triple G p c v hx hy hz
  rwa [TwoCycle.sym _ c z x,vanish G p h q j c T v hy hz,vanish G p h q j c T v hx hz,
    zero_lie,zero_lie,add_zero,add_zero] at g

include h c T v in
theorem raise (gen : product O O = S) : two (flag (laws G p)) 3 C := by
  refine TwoResult.raise _ c v (fun _ hx _ hy => vanish G p h q j c T v hx hy)
    (fun _ hx _ hy => image G p h q j c T v hx hy) ?_ ?_ ?_
  · intro Q m
    rw [← gen]; exact OddProducts.span.mpr m
  · intro i j x hx y hy; rw [add_zero]; exact FiveLayers.bracket (laws G p) i j x hx y hy
  exact fun _ hx => OddGlobal.exact_action G p ((laws G p).ys ((laws G p).uy hx))

end LieCharTwo.TwoKernel
