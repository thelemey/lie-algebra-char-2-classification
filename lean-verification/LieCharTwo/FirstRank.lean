import LieCharTwo.FirstClass

namespace LieCharTwo.FirstRank

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass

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

local notation "A₀" => (LieAlgebra.ad k L : C2 k L)

set_option maxHeartbeats 1300000

noncomputable def liftV (ha : G.χ a t = 1) (u : E) : W a := ⟨_,vwt G p q ha u⟩

include h ha in
theorem injective (u : E) (g : N a (liftV G p q ha u) = 0) : u = 0 := by
  have m : liftV G p q ha u ∈ range (N a) := by
    rw [(OddNeighbors.image G p.data p.rank ha).2]; exact mem_ker.mpr g
  have v : V G p q a u ∈ M₁ :=
    WeightBlocks.inside (A := fun a => range (N a)) (P := fun a => G.χ a t ≠ 0)
      (ha.trans_ne one_ne_zero) (liftV G p q ha u) m
  have e := (OddShifts.test G p h q q.o (oddV G p q ha u)).mpr v
  rw [up G p q q.o ha] at e
  exact (OddAtlas.inj G p q (q.o.val+a)) (e.trans (map_zero (Z G p q (q.o.val+a))).symm)

include h ha in
theorem detect (ia : Pair i a) (u : E)
    (test : ∀ v, form W G.χ a i (N a (liftV G p q ha u)) (liftV G p q ha v) = 0) : u = 0 := by
  apply injective G p h q ha
  apply (p.data.chart.nd a ia).1
  intro y
  obtain ⟨v,g,_⟩ := OddShifts.coordinates G p h q ha y.property
  have r : y - liftV G p q ha v ∈ range (N a) := by
    have e : (y : L) - V G p q a v ∈ (range (N a)).map (W a).subtype := by
      rw [← OddAtlas.inter G p ha]
      exact ⟨g,(W a).sub_mem y.property (vwt G p q ha v)⟩
    obtain ⟨x,hx,ex⟩ := e
    rwa [← (show x = y - liftV G p q ha v from Subtype.ext ex)]
  have w : form W G.χ a i (N a (liftV G p q ha u)) (y - liftV G p q ha v) = 0 := by
    change G.χ i ⁅(N a (liftV G p q ha u) : L),((y - liftV G p q ha v : W a) : L)⁆ = 0
    rw [OddBrackets.abelian G p.data p.rule _ _ (mem_range_self _ _) r,map_zero]
  rwa [map_sub,test,sub_zero] at w

variable {w : L} (d₀ : Label G p q j w) (l : J G t) (n : j ≠ l)

include d₀ h n in
theorem label_value : d (j.val+i) l.val = G.χ l.val w := by
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide : 0 < finrank k E)
  obtain ⟨v,nv⟩ := exists_ne (0 : E)
  obtain ⟨u,e⟩ := GradedForm.dual G p h q j v nv
  have g := pencil_scale G p q j l n u v
  rw [d₀.scale,e,mul_one,mul_one] at g
  exact g.symm

include d₀ h n in
theorem rank_four : finrank k E = 4 ∧ ∀ u : E,
    (∀ v, FirstPolar.pol (Q G p q j l w (j.val+i) A₀) u v = 0) → u = 0 := by
  have a := OddNeighbors.odd G p.data j.property.2 p.data.torus.2.1 rfl
  have f := pencil_free G p j l n
  obtain ⟨c,nc,e⟩ := p.data.pencil _ _ f
  refine ⟨p.rank,fun u hu => detect G p h q a ⟨f.1,f.2.1,f.2.2.2.1⟩ u (fun v => ?_)⟩
  let x := liftV G p q a u
  let y := liftV G p q a v
  have b := hu v
  rw [FirstClass.formula G p h q j a l w] at b
  change form W G.χ (j.val+i) j.val x y + (G.χ l.val w)⁻¹ * form W G.χ (j.val+i) l.val x y = 0 at b
  have r := SpecialRanks.along G (j := i) x y
  rw [add_assoc,PencilSwitch.cancel,add_zero] at r
  rw [r,e x y,label_value G p h q j d₀ l n,mul_add,← mul_assoc,inv_mul_cancel₀ (d₀.nz l),
    one_mul,← add_assoc,PencilElimination.twice (k := k),zero_add] at b
  exact (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (inv_ne_zero (d₀.nz l)))).resolve_left nc

end LieCharTwo.FirstRank
