import LieCharTwo.FirstWeight
import LieCharTwo.FirstClass
import LieCharTwo.GradedAction

namespace LieCharTwo.FirstBoundary

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight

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

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local notation "A" => (LieAlgebra.ad k L : C2 k L)
local notation "P" => flag (laws G p)

include ha in
theorem read_pair (u v : E) (hw : x ∈ W a) (e : x - V G p q a v ∈ M₁) :
    G.χ j.val ⁅x,Z G p q a u⁆ = B G p q j v u := by
  have g := GradedForm.same G p e (OddAtlas.mem G p q a u)
    ((W a).sub_mem hw (vwt G p q ha v)) (OddAtlas.wt G p q ha u)
  rw [sub_lie,sub_eq_zero] at g
  rw [g]
  exact GradedForm.eval G p q j ha v u

include h ha in
theorem middle (hy : y ∈ Y₀) (hw : y ∈ W j.val) (u : E) :
    G.χ j.val ⁅⁅y,V G p q a u⁆,Z G p q (j.val+a) u⁆ = 0 := by
  obtain ⟨D,⟨d,r⟩,_⟩ := GradedRep.complete G p h q j hy hw
  obtain ⟨w,z⟩ := GradedLabels.label G p h q j
  have alt := GradedAlt.alternating G p h q j
  obtain ⟨f⟩ := SymplecticFour.make _ (GradedForm.nondeg G p h q j) alt (GradedForm.sym G p q j) p.rank
  have t := GradedAction.negative G p h q j ha z f d r u
  rw [read_pair G p q j (OddNeighbors.odd G p.data j.property.2 ha rfl) u _
    (G.close _ _ _ hw _ (vwt G p q ha u)) t]
  rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,d u,alt u,smul_zero,zero_add]

include h ha in
theorem adjacent (u v : E) :
    G.χ j.val ⁅⁅low G p q j,Z G p q a v⁆,Z G p q (j.val+a) u⁆ = B G p q j v u :=
  read_pair G p q j (OddNeighbors.odd G p.data j.property.2 ha rfl) u v
    (G.close _ _ _ (low_wt G p q j) _ (wt G p q ha v)) (down G p h q j ha v)

variable {f : End k L} (hf : f ∈ unary (W 0) (fun x => LieAlgebra.ad k L x)) (o : one (flag (laws G p)) 2 f)

include h ha hf o in
theorem coboundary (u v : E) (e : Z G p q a v = f (V G p q a u)) :
    slot G p q j a (d1 A f) u = B G p q j v u := by
  have b := OddNeighbors.odd G p.data j.property.2 ha rfl
  have x := low_wt G p q j
  have y := G.close _ _ _ x _ (vwt G p q ha u)
  have z := GradedForm.same G p (odd_image G p hf o y b) (OddAtlas.mem G p q (j.val+a) u)
    (FirstWeight.linear G p hf y) (wt G p q b u)
  change G.χ j.val ⁅⁅f (low G p q j),V G p q a u⁆ + ⁅low G p q j,f (V G p q a u)⁆ -
    f ⁅low G p q j,V G p q a u⁆,Z G p q (j.val+a) u⁆ = _
  rw [sub_lie,z,sub_zero,add_lie,map_add,middle G p h q j ha (even_image G p hf o x j.property.2)
    (FirstWeight.linear G p hf x) u,zero_add,← e,adjacent G p h q j ha]

variable {w : L} (d₀ : Label G p q j w) (l : J G t)

include h ha hf o d₀ in
theorem boundary : Q G p q j l w a (d1 A f) = 0 := by
  funext u
  have g : f (V G p q a u) ∈ range (Z G p q a) := by
    rw [OddAtlas.onto G p q ha]
    exact ⟨odd_image G p hf o (vwt G p q ha u) ha,FirstWeight.linear G p hf (vwt G p q ha u)⟩
  obtain ⟨v,e⟩ := g
  rw [Q,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    coboundary G p h q j ha hf o u v e,coboundary G p h q l ha hf o u v e,
    d₀.scale l,← mul_assoc,inv_mul_cancel₀ (d₀.nz l),one_mul,PencilElimination.twice (k := k)] <;> rfl

variable {C : C2 k L} (hc : C ∈ binary (W 0) (fun x => LieAlgebra.ad k L x)) (ord : two (flag (laws G p)) 3 C)

include ha hc ord in
theorem higher : slot G p q j a C = 0 := by
  funext u
  have b := OddNeighbors.odd G p.data j.property.2 ha rfl
  have g := ord (-2) (-1) (low G p q j) (by rw [(P).lo]; trivial) _ (FourCycle.odd_mem (laws G p) (oddV G p q ha u))
  rw [show (-2 : ℤ) + -1 + 3 = 0 by decide] at g
  change C (low G p q j) (V G p q a u) ∈ Y₀ ⊔ M₁ at g
  have x := FirstWeight.bilinear G p hc (low_wt G p q j) (vwt G p q ha u)
  have m : C (low G p q j) (V G p q a u) ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ x,b])
  have d : C (low G p q j) (V G p q a u) ∈ M₁ := by
    obtain ⟨y,hy,v,hv,e⟩ := Submodule.mem_sup.mp g
    have z : y = 0 := (Submodule.disjoint_def.mp (laws G p).co.disjoint) _ ((laws G p).ys hy)
      (by rw [← e] at m; simpa using (O).sub_mem m ((laws G p).mo hv))
    rwa [← e,z,zero_add]
  rw [FirstClass.eval,GradedForm.same G p d (OddAtlas.mem G p q _ _) x (wt G p q b u),map_zero] <;> rfl

include h ha d₀ hf o hc in
theorem descends (match2 : two P 3 (C + d1 A f)) : Q G p q j l w a C = 0 := by
  have m := (binary (W 0) A).add_mem hc (RelativeMaps.relative (FilteredAction.law (W 0)) f hf)
  have g : Q G p q j l w a (C + d1 A f) = 0 := by
    rw [Q,LinearMap.add_apply,LinearMap.smul_apply,higher G p q j ha m match2,
      higher G p q l ha m match2,smul_zero,zero_add]
  rwa [map_add,boundary G p h q j ha hf o d₀ l,add_zero] at g

end LieCharTwo.FirstBoundary
