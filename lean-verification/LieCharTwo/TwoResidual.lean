import LieCharTwo.TwoEnds
import LieCharTwo.TwoRatio

namespace LieCharTwo.TwoResidual

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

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

variable {D : End k (range (N i))} (hd : D ∈ operators (B G p q j)) (hy : Rep G p q l D y)
  (td : SymplecticFour.tau (B G p q j) f D = 1)
  (n : J G t) (e : n.val = m.val+l.val)

variable (z : ∀ l, ∀ a, G.χ a t = 1 → mat G p q l C a = 0)

include h ha c T z hd hy in
theorem toral : ∃ d : k, upper G p q l C y a = d • (1 : End k E) := by
  obtain ⟨d,r⟩ := TwoRows.toral G p q ha c l hy.wt
  have g := TwoRows.equal G p h q j ha c l T hd hy
  rw [z _ _ ha,z _ _ (OddNeighbors.odd G p.data l.property.2 ha rfl),r] at g
  refine ⟨d,?_⟩
  apply LinearMap.ext
  intro u
  have e := g u
  simp only [LinearMap.zero_apply,map_zero,smul_zero,zero_add,add_zero] at e
  exact (eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans e)).trans (neg_eq_of_add_eq_zero_right (Transvections.twice (k := k) _))

include h ha c T z hd hy e in
theorem equality : upper G p q l C y a = middle G p q m l C y a := by
  have g := TwoRows.other G p h q j ha c l m T hd hy n e
  rw [z m _ ha,z m _ (OddNeighbors.odd G p.data l.property.2 ha rfl),z n _ ha] at g
  apply LinearMap.ext
  intro u
  have r := g u
  simp only [LinearMap.zero_apply,map_zero,smul_zero,zero_add,add_zero] at r
  exact (eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans r)).trans
    (neg_eq_of_add_eq_zero_right (Transvections.twice (k := k) _))

include h ha c T z in
theorem constant (hv : y ∈ Y₀) (hw : y ∈ W l.val) :
    upper G p q l C y a = upper G p q l C y i := by
  obtain ⟨D,⟨d,r⟩,_⟩ := T.full l y hv hw
  obtain ⟨v,u,g⟩ := OddTransport.pair G p
  have other : ∃ m : J G t, m.val ≠ l.val := by
    by_cases e : v.val = l.val
    · exact ⟨u,fun h => g (e.trans h.symm)⟩
    exact ⟨v,e⟩
  obtain ⟨m,ne⟩ := other
  let n : J G t := ⟨m.val+l.val,(line (show Pair m.val l.val from ⟨m.property.1,l.property.1,ne⟩) rfl).1.2.1,
    by rw [G.add _ p.data.torus.1,m.property.2,l.property.2,zero_add]⟩
  have hi := p.data.torus.2.1
  obtain ⟨u,e⟩ := toral G p h q j hi c l T d r z
  rw [equality G p h q j ha c l m T d r n rfl z,TwoRatio.shift G p q j ha c l m T r n rfl,
    ← equality G p h q j hi c l m T d r n rfl z,e,map_smul,SymplecticFour.scalar,smul_zero,
    mul_zero,zero_smul,add_zero]

noncomputable def coeff (f : SymplecticFour.Frame β) (C : C2 k L) (l : J G t) : L →ₗ[k] k :=
  (β f.x).comp ((posCoord G p q (l.val+i)).comp (C.flip (V₁ i f.y)))

include h ha c T z in
theorem value (hv : y ∈ Y₀) (hw : y ∈ W l.val) (u : E) :
    C y (V₁ a u) = Z₁ (l.val+a) (coeff G p q j f C l y • u) := by
  obtain ⟨D,⟨d,r⟩,_⟩ := T.full l y hv hw
  obtain ⟨b,e⟩ := toral G p h q j p.data.torus.2.1 c l T d r z
  have g : coeff G p q j f C l y = b := by
    change β f.x (upper G p q l C y i f.y) = b
    rw [e,LinearMap.smul_apply,one_apply_eq_self,map_smul,smul_eq_mul,f.xy,mul_one]
  have v := FirstWeight.bilinear G p c.rel hw (vwt G p q ha u)
  have w := OddNeighbors.odd G p.data l.property.2 ha rfl
  have p₁ := TwoCoords.pos_right G p q w v (odd_top G p v w (TwoCycle.upper _ c hv (oddV G p q ha u)))
  change Z₁ (l.val+a) (upper G p q l C y a u) = _ at p₁
  rw [constant G p h q j ha c l T z hv hw,e,LinearMap.smul_apply,one_apply_eq_self] at p₁
  rw [g]; exact p₁.symm

include h c T z in
theorem erase :
    ∃ g ∈ unary (W 0) A, one (flag (laws G p)) 2 g ∧
      (∀ m, ∀ a, G.χ a t = 1 → mat G p q m (C + d1 A g) a = 0) ∧
      ∀ l : J G t, ∀ y ∈ Y₀, y ∈ W l.val → ∀ a, G.χ a t = 1 → ∀ u,
        (C + d1 A g) y (V₁ a u) = 0 := by
  let D : J G t → End k L := fun l => (coeff G p q j f C l).smulRight (s₁ l)
  have im (l : J G t) (x : L) : D l x ∈ U₂ := (U₂).smul_mem (coeff G p q j f C l x) (high_mem G p q l)
  have top (l : J G t) (x : L) (_ : x ∈ W l.val) (v : x ∈ U₂) : D l x = 0 := by
    change β f.x (posCoord G p q (l.val+i) (C x (V₁ i f.y))) • s₁ l = 0
    rw [TwoExtreme.vanish _ c v (oddV G p q p.data.torus.2.1 f.y),map_zero,map_zero,zero_smul]
  obtain ⟨g,b,o,r,d⟩ := TwoBlocks.assemble G p D (fun _ => 0)
    (fun l x _ => (W l.val).smul_mem (coeff G p q j f C l x) (high_wt G p q l))
    (fun l x _ => (laws G p).uy (im l x)) (fun l x _ _ => im l x) top
    (fun a _ _ _ => (W a).zero_mem) (fun _ _ _ _ => (M₁).zero_mem) (fun _ _ _ _ _ => rfl)
  have eqn (m : J G t) (x : L) (hx : x ∈ W m.val) (a : I) (ha : G.χ a t = 1) (u : E) :
      (C + d1 A g) x (V₁ a u) = C x (V₁ a u) + (coeff G p q j f C m x) • Z₁ (m.val+a) u := by
    have e : g x = coeff G p q j f C m x • s₁ m := r _ x hx
    have w := G.close _ _ _ hx _ (vwt G p q ha u)
    change C x (V₁ a u) + (⁅g x,V₁ a u⁆ + ⁅x,g (V₁ a u)⁆ - g ⁅x,V₁ a u⁆) = _
    rw [d _ ha _ (vwt G p q ha u),d _ (OddNeighbors.odd G p.data m.property.2 ha rfl) _ w,
      LinearMap.zero_apply,LinearMap.zero_apply,lie_zero,add_zero,sub_zero,e,smul_lie,up G p q m ha]
  refine ⟨g,b,o,?_,?_⟩
  · intro m a ha
    apply LinearMap.ext
    intro u
    rw [TwoCoords.eval,eqn m _ (low_wt G p q m) _ ha,map_add,← TwoCoords.eval,z _ _ ha,
      LinearMap.zero_apply,zero_add,TwoCoords.kill G p q _ _
        (Submodule.mem_sup_right ((M₁).smul_mem _ (OddAtlas.mem G p q _ _)))]
  intro l y hy hw a ha u
  rw [eqn l _ hw _ ha,value G p h q j ha c l T z hy hw,map_smul,Transvections.twice (k := k)]

end LieCharTwo.TwoResidual
