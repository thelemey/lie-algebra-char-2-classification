import LieCharTwo.TwoChange
import LieCharTwo.TwoGrid
import LieCharTwo.MatrixGauge

namespace LieCharTwo.TwoNormal

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords SymplecticSix GradedRep GradedTable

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

include c h ha T in
theorem origin (zero : Q G p q j l w a C = 0) (ne : j.val ≠ l.val) :
    Q G p q j l w i C = 0 := by
  let n : J G t := ⟨j.val+l.val,(line (show Pair j.val l.val from ⟨j.property.1,l.property.1,ne⟩) rfl).1.2.1,
    by rw [G.add _ p.data.torus.1,j.property.2,l.property.2,zero_add]⟩
  have g := TwoGrid.grid G p h q j c l j T n rfl
  have hi := p.data.torus.2.1
  obtain ⟨z,e⟩ := MatrixGrid.constant β (GradedForm.dual G p h q j) (GradedForm.sym G p q j)
    ⟨a,ha⟩ g ⟨i,hi⟩
  change mat G p q j C a + mat G p q l C a + (mat G p q j C i + mat G p q l C i) = z • (1 : End k E) at e
  funext u
  have d := congrArg (fun D : End k E => β (D u) u) e
  change β (((mat G p q j C a + mat G p q l C a) + (mat G p q j C i + mat G p q l C i)) u) u =
    β ((z • (1 : End k E)) u) u at d
  rw [LinearMap.add_apply,map_add,LinearMap.add_apply,← TwoCoords.value G p h q j ha C c.rel l T.label,
    ← TwoCoords.value G p h q j hi C c.rel l T.label,zero,Pi.zero_apply,zero_add,
    LinearMap.smul_apply,one_apply_eq_self,map_smul,LinearMap.smul_apply,T.alt u,smul_zero] at d
  exact d

structure Scalar (C : C2 k L) (s : J G t → I → k) : Prop where
  first : ∀ a, G.χ a t = 1 → s j a = 0
  base : ∀ m, s m i = 0
  eqn : ∀ m, ∀ a, G.χ a t = 1 → mat G p q m C a = s m a • (1 : End k E)

include c h ha T in
theorem reduce (zero : Q G p q j l w a C = 0) (ne : j.val ≠ l.val) :
    ∃ g ∈ unary (W 0) A, one (flag (laws G p)) 2 g ∧
      ∃ s, Scalar G p q j (C + d1 A g) s := by
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide : 0 < finrank k E)
  have z := origin G p h q j ha c l T zero ne
  have hi := p.data.torus.2.1
  choose D hd s b e using TwoGrid.normalize G p h q j hi c l T z ne
  let r (m : J G t) (u : I) := G.χ (m.val+u) w / G.χ m.val w
  let F (m : J G t) := D m + (r m i * τ (D m)) • (1 : End k E)
  have hf (m : J G t) : F m ∈ operators β :=
    (operators β).add_mem (hd m) ((operators β).smul_mem _ (show (1 : End k E) ∈ operators β from fun x => T.alt x))
  obtain ⟨g,bg,u,eqn⟩ := TwoChange.realize G p h q j T F hf (mat G p q j C)
  refine ⟨g,bg,u,fun m x => s m x + (r m i + r m x)*τ (D m),⟨?_,?_,?_⟩⟩
  · intro x hx
    have d := e j i hi
    rw [b] at d
    obtain ⟨m,n⟩ := MatrixGauge.base d (e j x hx)
    rw [m,map_zero,mul_zero,n,zero_add]
  · intro m
    rw [b,Transvections.twice (k := k),zero_mul,zero_add]
  intro m x hx
  rw [TwoChange.add,eqn m x hx]
  exact MatrixGauge.adjust τ (SymplecticFour.scalar β f) (r m i) (r m x) (e m x hx)

include h T in
theorem erase {s : J G t → I → k} (b : Scalar G p q j C s) (d : k)
    (e : ∀ m : J G t, ∀ a, G.χ a t = 1 → s m a = d * (1+1/G.χ m.val w) * G.χ a w) :
    ∃ g ∈ unary (W 0) A, one (flag (laws G p)) 2 g ∧
      ∀ m : J G t, ∀ a, G.χ a t = 1 → mat G p q m (C + d1 A g) a = 0 := by
  let D := d • SymplecticFour.phi β f.x f.y
  have hd : D ∈ operators β := (operators β).smul_mem d (wedge β _ _)
  have t₀ : τ D = d := by
    unfold D
    rw [map_smul,
      SymplecticFour.trace β T.alt (GradedForm.sym G p q j) p.rank f,f.xy,smul_eq_mul,mul_one]
  let R (a : I) := D + (τ D * (G.χ a w+1)) • (1 : End k E)
  obtain ⟨g,bg,u,r⟩ := TwoChange.realize G p h q j T (fun _ => D) (fun _ => hd) R
  refine ⟨g,bg,u,fun m a ha => ?_⟩
  rw [TwoChange.add,b.eqn _ _ ha,r _ _ ha,G.add _ T.label.tor]
  exact MatrixGauge.erase τ (D := D) (a := G.χ a w) (T.label.nz m) (by rw [t₀,e m a ha])

end LieCharTwo.TwoNormal
