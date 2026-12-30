import LieCharTwo.TwoNormal
import LieCharTwo.MatrixRatio

namespace LieCharTwo.TwoRatio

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

variable {s : J G t → I → k} (b : Scalar G p q j C s)
  {D : End k (range (N i))} (hd : D ∈ operators (B G p q j)) (hy : Rep G p q l D y)
  (td : SymplecticFour.tau (B G p q j) f D = 1)
  (n : J G t) (e : n.val = m.val+l.val)

include c ha T hy e in
theorem shift :
    middle G p q m l C y a = middle G p q m l C y i +
      (G.χ a w / G.χ n.val w * τ (middle G p q m l C y i)) • (1 : End k E) := by
  obtain ⟨K,hK,r,g⟩ := TwoRows.action G p q j p.data.torus.2.1 c l m T hy.inside hy.wt n e
  have z : middle G p q m l C y a = K + (G.χ (n.val+a) w / G.χ n.val w * τ K) • (1 : End k E) := by
    apply LinearMap.ext
    intro u
    change π₁ (m.val+(l.val+a)) ⁅C (x₁ m) y,V₁ a u⁆ = K u + (G.χ (n.val+a) w / G.χ n.val w * τ K) • u
    rw [← add_assoc,← e]
    exact TwoCoords.read G p q (OddNeighbors.odd G p.data n.property.2 ha rfl) (T.odd n K hK _ r _ ha u).2
  rw [g,z,map_add,map_smul,SymplecticFour.scalar,smul_zero,add_zero,add_assoc,← add_smul,
    G.add _ T.label.tor n.val i,T.label.zero,add_zero,G.add _ T.label.tor,add_div,add_mul]

include c h T b hd hy td e in
theorem base :
    MatrixSystem.Row (upper G p q l C y i) (middle G p q m l C y i) D
      ((0 : k) • 1) (s m (l.val+i) • 1) ((0 : k) • 1) (G.χ m.val w) (G.χ l.val w) (G.χ l.val w) 1 := by
  have hi := p.data.torus.2.1
  have hl := OddNeighbors.odd G p.data l.property.2 hi rfl
  have u := TwoRows.other G p h q j hi c l m T hd hy n e
  rwa [b.eqn _ _ hi,b.eqn _ _ hl,b.eqn _ _ hi,b.base,b.base,G.add _ T.label.tor,T.label.zero,add_zero,td] at u

include c h T b hd hy td in
theorem same :
    ∃ z : k, MatrixSystem.Row (upper G p q l C y i) (z • 1) D
      ((0 : k) • 1) (s l (l.val+i) • 1) 0 (G.χ l.val w) (G.χ l.val w) (G.χ l.val w) 1 := by
  have hi := p.data.torus.2.1
  have hl := OddNeighbors.odd G p.data l.property.2 hi rfl
  obtain ⟨z,g⟩ := TwoRows.toral G p q hi c l hy.wt
  have u := TwoRows.equal G p h q j hi c l T hd hy
  refine ⟨z,?_⟩
  rwa [g,b.eqn _ _ hi,b.eqn _ _ hl,b.base,G.add _ T.label.tor,T.label.zero,add_zero,td] at u

include c h T b hd hy td e in
theorem axis (φ : End k E →ₗ[k] k) (v : φ 1 = 1) :
    G.χ l.val w/G.χ n.val w*(s m (l.val+i)+s l (l.val+i)) +
      (φ (upper G p q l C y (l.val+i)) - φ (upper G p q l C y i)) +
      (G.χ m.val w/G.χ l.val w*s m (l.val+i) + G.χ n.val w/G.χ l.val w*s n (l.val+i)) = s m (l.val+i) := by
  have hi := p.data.torus.2.1
  have hl := OddNeighbors.odd G p.data l.property.2 hi rfl
  obtain ⟨z,g⟩ := same G p h q j c l T b hd hy td
  have u := TwoRows.other G p h q j hl c l m T hd hy n e
  rw [← add_assoc l.val,PencilSwitch.cancel,zero_add,b.eqn _ _ hl,b.eqn _ _ hi,b.eqn _ _ hl,b.base,T.label.zero,td] at u
  have t := shift G p q j hl c l m T hy n e
  rw [G.add _ T.label.tor l.val i,T.label.zero,add_zero] at t
  exact MatrixRatio.axis τ (SymplecticFour.scalar β f) td φ v (T.label.nz l)
    (by rw [e,G.add _ T.label.tor]) (base G p h q j c l m T b hd hy td n e) g u t

include c h T b e in
theorem squares :
    G.χ m.val w ^ 2 * (s m (l.val+i)+s l (l.val+i)) =
    G.χ n.val w ^ 2 * (s n (l.val+i)+s l (l.val+i)) := by
  let D := SymplecticFour.phi β f.x f.y
  have d : D ∈ operators β := wedge β f.x f.y
  have t : τ D = 1 := (SymplecticFour.trace β T.alt (GradedForm.sym G p q j) p.rank f f.x f.y).trans f.xy
  obtain ⟨y,r⟩ := T.onto l D d
  let φ : End k E →ₗ[k] k :=
    { toFun := fun D => β f.x (D f.y)
      map_add' := by intros; simp only [LinearMap.add_apply,map_add]
      map_smul' := by intros; simp only [LinearMap.smul_apply,map_smul,RingHom.id_apply] }
  have v : φ 1 = 1 := f.xy
  have z : m.val = n.val + l.val := by rw [e,add_assoc,PencilSwitch.cancel,add_zero]
  have u : l.val = m.val + n.val := by rw [e,← add_assoc,PencilSwitch.cancel,zero_add]
  exact MatrixRatio.ratio (T.label.nz m) (T.label.nz n) (T.label.nz l)
    (by rw [← G.add _ T.label.tor,← u]) (axis G p h q j c l m T b d r t n e φ v)
    (axis G p h q j c l n T b d r t m z φ v)

include c h ha T b e in
theorem delta (z : ∀ a, G.χ a t = 1 → s l a = 0) :
    s m a + s m (l.val+a) = s m (l.val+i) := by
  let D := SymplecticFour.phi β f.x f.y
  have d : D ∈ operators β := wedge β f.x f.y
  have t₀ : τ D = 1 := (SymplecticFour.trace β T.alt (GradedForm.sym G p q j) p.rank f f.x f.y).trans f.xy
  obtain ⟨y,r⟩ := T.onto l D d
  obtain ⟨x,g⟩ := same G p h q j c l T b d r t₀
  have g₁ := MatrixRatio.initial τ (SymplecticFour.scalar β f) t₀ (base G p h q j c l m T b d r t₀ n e) g
  rw [z _ (OddNeighbors.odd G p.data l.property.2 p.data.torus.2.1 rfl),add_zero] at g₁
  have hl := OddNeighbors.odd G p.data l.property.2 ha rfl
  have u := TwoRows.other G p h q j ha c l m T d r n e
  have v := TwoRows.equal G p h q j ha c l T d r
  obtain ⟨d₁,q₁⟩ := TwoRows.toral G p q ha c l r.wt
  rw [b.eqn _ _ ha,b.eqn _ _ hl,b.eqn _ _ ha] at u
  rw [b.eqn _ _ ha,b.eqn _ _ hl,← zero_smul k (1 : End k E)] at v
  have u₁ := MatrixSystem.difference u τ (SymplecticFour.scalar β f) t₀
  have v₁ := MatrixSystem.difference v τ (SymplecticFour.scalar β f) t₀
  rw [q₁,map_smul,SymplecticFour.scalar,smul_zero,z _ ha,z _ hl,zero_add,zero_add,add_zero] at v₁
  rw [shift G p q j ha c l m T r n e,map_add,map_smul,SymplecticFour.scalar,smul_zero,
    add_zero,g₁,v₁,add_zero] at u₁
  linear_combination u₁ - Transvections.twice (k := k) (s m (l.val+i))

end LieCharTwo.TwoRatio
