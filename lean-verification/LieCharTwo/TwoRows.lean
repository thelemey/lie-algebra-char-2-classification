import LieCharTwo.TwoCoords
import LieCharTwo.GradedTable
import LieCharTwo.MatrixSystem

namespace LieCharTwo.TwoRows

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

noncomputable def upper (l : J G t) (C : C2 k L) (y : L) (a : I) : End k E :=
  (posCoord G p q (l.val+a)).comp ((C y).comp (V₁ a))

noncomputable def middle (m l : J G t) (C : C2 k L) (y : L) (a : I) : End k E :=
  (π₁ (m.val+(l.val+a))).comp ((A (C (x₁ m) y)).comp (V₁ a))

include c in
theorem even (hy : y ∈ Y₀) (hw : y ∈ W l.val) :
    C (x₁ m) y ∈ Y₀ ∧ C (x₁ m) y ∈ W (m.val+l.val) := by
  have g := FirstWeight.bilinear G p c.rel (low_wt G p q m) hw
  have e : G.χ (m.val+l.val) t = 0 := by rw [G.add _ p.data.torus.1,m.property.2,l.property.2,zero_add]
  exact ⟨even_middle G p g e (TwoCycle.middle _ c _ hy),g⟩

include c ha h in
theorem mixed (hy : y ∈ Y₀) (hw : y ∈ W l.val) (u : E) :
    π₁ (m.val+(l.val+a)) ⁅x₁ m,C y (V₁ a u)⁆ = upper G p q l C y a u := by
  have g := FirstWeight.bilinear G p c.rel hw (vwt G p q ha u)
  have e := OddNeighbors.odd G p.data l.property.2 ha rfl
  exact down_read G p h q m e g
    (odd_top G p g e (TwoCycle.upper _ c hy (oddV G p q ha u)))

include ha T in
theorem act {D : End k E} (hd : D ∈ operators β) (hy : Rep G p q l D y) (u : E) :
    π₁ (m.val+(l.val+a)) ⁅y,V₁ (m.val+a) u⁆ =
      D u + ((G.χ (l.val+a) w + G.χ m.val w) / G.χ l.val w * τ D) • u := by
  have g := OddNeighbors.odd G p.data m.property.2 ha rfl
  have e := TwoCoords.read G p q (OddNeighbors.odd G p.data l.property.2 g rfl) (T.odd l D hd y hy _ g u).2
  rw [add_left_comm l.val m.val, G.add _ T.label.tor m.val,add_comm (G.χ m.val w)] at e
  exact e

include c ha h T in
theorem row {D : End k E} (hd : D ∈ operators β) (hy : Rep G p q l D y)
    (z : L) (R : End k E) (hz : ⁅y,x₁ m⁆ - z ∈ Y₀)
    (hr : ∀ u, π₁ (m.val+(l.val+a)) (C z (V₁ a u)) =
      ((G.χ m.val w+G.χ l.val w)/G.χ l.val w * τ D) • R u) :
    MatrixSystem.Row (upper G p q l C y a) (middle G p q m l C y a) D
      (mat G p q m C a) (mat G p q m C (l.val+a)) R (G.χ m.val w) (G.χ l.val w) (G.χ (l.val+a) w) (τ D) := by
  intro u
  have g := TwoCycle.project _ c _ (TwoCoords.kill G p q (m.val+(l.val+a))) (low_mem G p q m)
    hy.inside (oddV G p q ha u) hz (T.odd _ D hd y hy _ ha u).2 (residue G p h q m ha C c.rel u)
  rw [mixed G p h q ha c l m hy.inside hy.wt,act G p q j ha l m T hd hy,hr] at g
  exact g

include c ha h T in
theorem equal {D : End k E} (hd : D ∈ operators β) (hy : Rep G p q l D y) :
    MatrixSystem.Row (upper G p q l C y a) (middle G p q l l C y a) D
      (mat G p q l C a) (mat G p q l C (l.val+a)) 0 (G.χ l.val w) (G.χ l.val w) (G.χ (l.val+a) w) (τ D) := by
  apply row G p h q j ha c l l T hd hy 0
  · rw [sub_zero]; exact (T.equal l D hd y hy).2.1
  intro u
  rw [map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,smul_zero]

include c ha h T in
theorem other {D : End k E} (hd : D ∈ operators β) (hy : Rep G p q l D y)
    (n : J G t) (e : n.val = m.val+l.val) :
    MatrixSystem.Row (upper G p q l C y a) (middle G p q m l C y a) D
      (mat G p q m C a) (mat G p q m C (l.val+a)) (mat G p q n C a)
      (G.χ m.val w) (G.χ l.val w) (G.χ (l.val+a) w) (τ D) := by
  refine row G p h q j ha c l m T hd hy _ _ ((T.outer l m n e).2 D hd y hy).2 ?_
  intro u
  rw [map_smul,LinearMap.smul_apply,map_smul,TwoCoords.eval,e,add_assoc,G.add _ T.label.tor m.val l.val]

include c ha in
theorem toral (hy : y ∈ W l.val) :
    ∃ z : k, middle G p q l l C y a = z • (1 : End k E) := by
  have g := FirstWeight.bilinear G p c.rel (low_wt G p q l) hy
  rw [PencilSwitch.cancel] at g
  refine ⟨G.χ a (C (x₁ l) y),?_⟩
  apply LinearMap.ext
  intro u
  change π₁ (l.val+(l.val+a)) ⁅C (x₁ l) y,V₁ a u⁆ = G.χ a (C (x₁ l) y) • u
  rw [← add_assoc,PencilSwitch.cancel,zero_add,G.act _ g _ _ (vwt G p q ha u),map_smul,TwoCoords.left G p q ha]

include c ha T in
theorem action (hy : y ∈ Y₀) (hw : y ∈ W l.val) (n : J G t) (e : n.val = m.val+l.val) :
    ∃ D ∈ operators β, Rep G p q n D (C (x₁ m) y) ∧
      middle G p q m l C y a = D + (G.χ (n.val+a) w / G.χ n.val w * τ D) • (1 : End k E) := by
  obtain ⟨s,r⟩ := even G p q c l m hy hw
  rw [← e] at r
  obtain ⟨D,⟨d,v⟩,_⟩ := T.full n _ s r
  refine ⟨D,d,v,?_⟩
  apply LinearMap.ext
  intro u
  change π₁ (m.val+(l.val+a)) ⁅C (x₁ m) y,V₁ a u⁆ = D u + (G.χ (n.val+a) w / G.χ n.val w * τ D) • u
  rw [← add_assoc,← e]
  exact TwoCoords.read G p q (OddNeighbors.odd G p.data n.property.2 ha rfl) (T.odd n D d _ v _ ha u).2

include c ha h T in
theorem equation {D : End k E} (hd : D ∈ operators β) (n : J G t) (e : n.val = m.val+l.val) (u : E) :
    MatrixRows.equation β (mat G p q m C a) (mat G p q l C a) (mat G p q n C a)
      (mat G p q m C (l.val+a)) (mat G p q l C (l.val+a)) (G.χ m.val w) (G.χ l.val w)
      (G.χ (l.val+a) w) D (τ D) u := by
  obtain ⟨y,hy⟩ := T.onto l D hd
  apply MatrixSystem.compare β (T.label.nz l) _ _ (other G p h q j ha c l m T hd hy n e)
    (equal G p h q j ha c l T hd hy)
  · obtain ⟨K,d,_,g⟩ := action G p q j ha c l m T hy.inside hy.wt n e
    rw [g]
    exact (operators β).add_mem d ((operators β).smul_mem _ (show (1 : End k E) ∈ operators β from fun x => T.alt x))
  obtain ⟨z,g⟩ := toral G p q ha c l hy.wt
  rw [g]
  exact (operators β).smul_mem _ (show (1 : End k E) ∈ operators β from fun x => T.alt x)

end LieCharTwo.TwoRows
