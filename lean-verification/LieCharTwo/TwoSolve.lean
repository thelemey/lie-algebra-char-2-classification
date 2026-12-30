import LieCharTwo.TwoTrace
import LieCharTwo.TwoRatio

namespace LieCharTwo.TwoSolve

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




include c h T b in
theorem sum (e : n.val = l.val+j.val) (v : m = l ∨ m = n) :
    s m (n.val+i) = s m (j.val+i) + s m (l.val+i) := by
  have ha := OddNeighbors.odd G p.data l.property.2 p.data.torus.2.1 rfl
  have g : ∃ r : J G t, r.val = m.val+j.val := by
    rcases v with rfl|rfl
    · exact ⟨n,e⟩
    exact ⟨l,by rw [e,add_assoc,PencilSwitch.cancel,add_zero]⟩
  obtain ⟨r,z⟩ := g
  have a := TwoRatio.delta G p h q j ha c j m T b r z b.first
  rw [← add_assoc,add_comm j.val l.val,← e] at a
  linear_combination a - Transvections.twice (k := k) (s m (l.val+i))

include c h T b in
theorem extend (ne : j.val ≠ l.val) (e : n.val = l.val+j.val) (v : m = l ∨ m = n) (d : k)
    (u : s m (j.val+i) = d) (r : s m (l.val+i) = d * G.χ l.val w)
    (x : I) (hx : G.χ x t = 1) : s m x = d * G.χ x w := by
  have a : G.χ (x+i) t = 0 := by
    rw [G.add _ p.data.torus.1,hx,p.data.torus.2.1,Transvections.twice (k := k)]
  have step (z : I) (g : x+i = z) : x = z+i := by rw [← g,add_assoc,PencilSwitch.cancel,add_zero]
  rcases OddTransport.cover G p j l ne a with g|g|g|g
  · rw [step _ g,zero_add,b.base,T.label.zero,mul_zero]
  · rw [step _ g,u,G.add _ T.label.tor,T.label.unit,T.label.zero,add_zero,mul_one]
  · rw [step _ g,r,G.add _ T.label.tor,T.label.zero,add_zero]
  rw [step _ g,add_comm j.val l.val,← e,sum G p h q j c l m T b n e v,u,r,
    G.add _ T.label.tor n.val i,T.label.zero,add_zero,e,G.add _ T.label.tor,T.label.unit,mul_add,mul_one]

set_option maxHeartbeats 1300000 in
include c h T b in
theorem formula (ne : j.val ≠ l.val) : ∃ d : k, ∀ m : J G t, ∀ a, G.χ a t = 1 →
    s m a = d * (1+1/G.χ m.val w) * G.χ a w := by
  let n : J G t := ⟨l.val+j.val,(line (show Pair l.val j.val from ⟨l.property.1,j.property.1,Ne.symm ne⟩) rfl).1.2.1,
    by rw [G.add _ p.data.torus.1,l.property.2,j.property.2,zero_add]⟩
  have e : n.val = l.val+j.val := rfl
  have f₁ : n.val = j.val+l.val := e.trans (add_comm _ _)
  have f₂ : G.χ n.val w = 1+G.χ l.val w := by rw [f₁,G.add _ T.label.tor,T.label.unit]
  have hi := p.data.torus.2.1
  have a := TwoRatio.squares G p h q j c j l T b n e
  have g := TwoRatio.squares G p h q j c l j T b n f₁
  rw [b.first _ (OddNeighbors.odd G p.data j.property.2 hi rfl),add_zero,add_zero] at a
  rw [T.label.unit,one_pow,one_mul,b.first _ (OddNeighbors.odd G p.data l.property.2 hi rfl),zero_add,
    add_comm (s n _)] at g
  have r := TwoTrace.last G p h q j c l T b n e
  rw [sum G p h q j c l l T b n e (Or.inl rfl)] at r
  obtain ⟨d,x,y,z,t₀⟩ := MatrixScalars.solve (T.label.nz l) (T.label.nz n) f₂ a g r
  refine ⟨d,fun m => ?_⟩
  rcases OddTransport.cover G p j l ne m.property.2 with m₀|m₀|m₀|m₀
  · exact (m.property.1 m₀).elim
  · obtain rfl : m = j := Subtype.ext m₀
    intro a ha
    rw [b.first _ ha,T.label.unit,div_one,Transvections.twice (k := k),mul_zero,zero_mul]
  · obtain rfl : m = l := Subtype.ext m₀
    exact extend G p h q j c l l T b n ne e (Or.inl rfl) _ x y
  obtain rfl : m = n := Subtype.ext (m₀.trans f₁.symm)
  exact extend G p h q j c l n T b n ne e (Or.inr rfl) _ z t₀

include h ha c T in
theorem eliminate (ne : j.val ≠ l.val) (zero : Q G p q j l w a C = 0) :
    ∃ g ∈ unary (W 0) A, one (flag (laws G p)) 2 g ∧
      ∀ m : J G t, ∀ b, G.χ b t = 1 → mat G p q m (C + d1 A g) b = 0 := by
  obtain ⟨g,bg,u,s,d⟩ := TwoNormal.reduce G p h q j ha c l T zero ne
  have o : two (flag (laws G p)) 0 A := by
    intro i j x hx y hy
    rw [add_zero]; exact FiveLayers.bracket (laws G p) i j x hx y hy
  have v := TwoGauge.correct _ c o bg u
  obtain ⟨z,e⟩ := formula G p h q j v l T d ne
  obtain ⟨g',bg',u',r⟩ := TwoNormal.erase G p h q j T d z e
  refine ⟨g+g',(unary (W 0) A).add_mem bg bg',fun i x hx => Submodule.add_mem _ (u _ x hx) (u' _ x hx),?_⟩
  rwa [map_add,← add_assoc]

end LieCharTwo.TwoSolve
