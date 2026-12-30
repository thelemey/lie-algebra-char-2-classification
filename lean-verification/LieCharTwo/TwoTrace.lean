import LieCharTwo.TwoEnds

namespace LieCharTwo.TwoTrace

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
  (n : J G t) (e : n.val = m.val+l.val)

include h in
theorem extract (f : SymplecticFour.Frame β) :
    ∃ π : L →ₗ[k] k, (∀ v ∈ Y₀ ⊔ O, π v = 0) ∧ π (x₁ n) = 1 := by
  let R : L →ₗ[k] k := (β f.x).comp ((π₁ (n.val+i)).comp ((A).flip (Z₁ i f.y)))
  have g (v : L) : R v = β f.x (π₁ (n.val+i) ⁅v,Z₁ i f.y⁆) := rfl
  refine ⟨R,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    have m := OddAtlas.mem G p q i f.y
    have d := (laws G p).ym _ hx _ m
    have e := (laws G p).mix _ m _ hy
    rw [g,add_lie,TwoCycle.lie (k := k) y,map_add,TwoCoords.kill G p q _ _ (Submodule.mem_sup_right d),
      TwoCoords.kill G p q _ _ (Submodule.mem_sup_left e),add_zero,map_zero]
  have hi := p.data.torus.2.1
  rw [g,TwoCoords.read G p q (OddNeighbors.odd G p.data n.property.2 hi rfl) (down G p h q n hi f.y),f.xy]

variable {π : L →ₗ[k] k} (kill : ∀ v ∈ Y G i t r ⊔ eig t (1 : k), π v = 0) (unit : π (low G p q n) = 1)

include kill unit in
theorem read {z : k} (g : x - z • x₁ n ∈ Y₀) : π x = z := by
  have t := kill _ (Submodule.mem_sup_left g)
  rwa [map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_eq_zero] at t

include c ha in
theorem pair (u v : E) :
    C (V₁ a u) (V₁ (l.val+a) v) ∈ Y₀ ∧ C (V₁ a u) (V₁ (l.val+a) v) ∈ W l.val := by
  have r := OddNeighbors.odd G p.data l.property.2 ha rfl
  have g := FirstWeight.bilinear G p c.rel (vwt G p q ha u) (vwt G p q r v)
  rw [add_left_comm,PencilSwitch.cancel,add_zero] at g
  have t := c.ord (-1) (-1) _ (FourCycle.odd_mem (laws G p) (oddV G p q ha u))
    _ (FourCycle.odd_mem (laws G p) (oddV G p q r v))
  rw [show (-1 : ℤ)+ -1+2 = 0 by decide] at t
  exact ⟨even_middle G p g l.property.2 t,g⟩

include c h T b e in
theorem trace {K : End k E} (k₀ : K ∈ operators β)
    (r₀ : Rep G p q l K (C (V₁ i f.x) (V₁ (l.val+i) f.y))) :
    G.χ n.val w/G.χ l.val w * τ K + G.χ n.val w * s m (l.val+i) +
      G.χ l.val w * (s m (n.val+i) + s l (n.val+i)) = 0 := by
  obtain ⟨π,kp,up⟩ := extract G p h q j n f
  have hi := p.data.torus.2.1
  have hl := OddNeighbors.odd G p.data l.property.2 hi rfl
  have a := residue G p h q m hi C c.rel f.x
  rw [b.eqn _ _ hi,b.base,zero_smul,LinearMap.zero_apply,map_zero] at a
  have d := residue G p h q m hl C c.rel f.y
  rw [b.eqn _ _ hl,LinearMap.smul_apply,one_apply_eq_self,map_smul,← add_assoc,← e] at d
  have v := (T.pairs i hi l f.x f.y).2.1
  rw [f.xy,mul_one] at v
  have g := TwoExtreme.pair _ c π kp (low_mem G p q m) (oddV G p q hi f.x)
    (oddV G p q hl f.y) a d v
  have y := read G p q n kp up ((T.outer l m n e).2 K k₀ _ r₀).2
  have z := read G p q n kp up (T.pairs i hi n f.x f.y).2.1
  rw [f.xy,mul_one] at z
  have u := read G p q n kp up (TwoEnds.coefficient G p h q j c l m b n e)
  rw [zero_lie,map_zero,zero_add,y,lie_smul,map_smul,z,map_smul,map_smul,u,smul_eq_mul,
    smul_eq_mul,mul_comm (s m (l.val+i))] at g
  exact g

include c h T b in
theorem last (u : n.val = m.val+j.val) :
    s m (j.val+i) + s m (n.val+i) / G.χ n.val w =
    s n (j.val+i) + s n (m.val+i) / G.χ m.val w := by
  have hi := p.data.torus.2.1
  obtain ⟨a,r⟩ := pair G p q hi c j f.x f.y
  obtain ⟨K,⟨d,y⟩,_⟩ := T.full j _ a r
  have v : m.val = n.val+j.val := by rw [u,add_assoc,PencilSwitch.cancel,zero_add]
  have x := trace G p h q j c j m T b n u d y
  have z := trace G p h q j c j n T b m v d y
  rw [T.label.unit,div_one,one_mul,b.first _ (OddNeighbors.odd G p.data n.property.2 hi rfl),add_zero] at x
  rw [T.label.unit,div_one,one_mul,b.first _ (OddNeighbors.odd G p.data m.property.2 hi rfl),add_zero] at z
  have nm := T.label.nz m
  have nn := T.label.nz n
  apply mul_left_cancel₀ (mul_ne_zero nm nn)
  rw [mul_add,mul_add (G.χ m.val w * G.χ n.val w),mul_assoc _ _ (_ / _),mul_div_cancel₀ _ nn,
    mul_comm (G.χ m.val w) (G.χ n.val w),mul_assoc _ _ (_ / _),mul_div_cancel₀ _ nm]
  linear_combination G.χ m.val w * x - G.χ n.val w * z

end LieCharTwo.TwoTrace
