import LieCharTwo.FourCycle
import LieCharTwo.FourPair
import LieCharTwo.FourShift

namespace LieCharTwo.FourValues

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift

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

variable {C : C2 k L} (c : FourCycle.Closed (laws G p) (W 0) C) {l : I}
  (hb : G.χ b t = 1) (hl : G.χ l t = 1)

include p in
theorem index (ha : G.χ a t = 1) (hb : G.χ b t = 1) (n : a ≠ b) :
    ∃ j : J G t, b = j.val+a := by
  have g : b+a ≠ 0 := by
    intro e
    apply n
    exact add_right_cancel ((PencilSwitch.cancel a).trans e.symm : a+a = b+a)
  exact ⟨⟨b+a,g,by rw [G.add _ p.data.torus.1,hb,ha,PencilElimination.twice (k := k)]⟩,
    by change b = b+a+a; rw [add_assoc,PencilSwitch.cancel,add_zero]⟩

include ha hb h in
theorem orthogonal {u v : E} (g : B G p q j u v = 0) :
    ⁅V G p q a u,V G p q b v⁆ ∈ Y₀ := by
  by_cases e : a = b
  · subst b; exact FourShift.tor G p (PencilSwitch.same G (vwt G p q ha u) (vwt G p q ha v))
  obtain ⟨l,rfl⟩ := index G p ha hb e
  obtain ⟨d,f⟩ := GradedLabels.proportional G p q j l
  have w := GradedForm.negative G p h q l ha u v
  rwa [f,g,mul_zero,zero_smul,sub_zero] at w

include c in
theorem cycle {z : L} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) :
    ⁅C x y,z⁆ + ⁅C y z,x⁆ + ⁅C z x,y⁆ + (C ⁅x,y⁆ z + C ⁅y,z⁆ x + C ⁅z,x⁆ y) = 0 :=
  FourCycle.triple _ c p.data.torus.1
    (fun _ hx => (SpecialSizes.mem.mp hx).trans (zero_smul k _))
    (fun _ hy => (SpecialSizes.mem.mp hy).trans (one_smul k _)) hx hy hz

include ha hb h c in
theorem vanish (u v : E) (g : ⁅V G p q a u,V G p q b v⁆ ∈ Y₀) :
    C (V G p q a u) (V G p q b v) = 0 := by
  obtain ⟨w,e,n⟩ := FourPair.third (B G p q q.o) p.rank u v
  have m := oddV G p q ha u
  have r := oddV G p q hb v
  have d := oddV G p q ha w
  have f := orthogonal G p h q q.o hb ha e
  have z := FourShift.tor G p (PencilSwitch.same G (vwt G p q ha w) (vwt G p q ha u))
  have l := cycle G p c m r d
  rw [FourCycle.vanish _ c (Submodule.mem_sup_left g) d,
    FourCycle.vanish _ c (Submodule.mem_sup_left f) m,FourCycle.vanish _ c (Submodule.mem_sup_left z) r,
    add_zero,add_zero,add_zero] at l
  exact isolate G p q (FourCycle.top _ c m r) (FourCycle.top _ c r d) (FourCycle.top _ c d m) ha hb n l

include ha hb h c in
theorem factor {u v : E} (g : B G p q j u v = 1) (s w : E) :
    C (V G p q a s) (V G p q b w) = B G p q j s w • C (V G p q a u) (V G p q b v) := by
  let H := ((C.comp (V G p q a)).flip.comp (V G p q b)).flip
  exact FourPair.factor _ (GradedForm.dual G p h q j) H
    (fun x y e => vanish G p h q ha c hb x y (orthogonal G p h q j ha hb e)) g s w

include ha hl h c in
theorem low_value {u v w : E} (g : B G p q j u v = 1)
    (m : B G p q j w u = 0) (n : B G p q j w v = 0) :
    C (low G p q j) (V G p q l w) + ⁅C (V G p q a u) (V G p q (j.val+a) v),V G p q l w⁆ = 0 := by
  have b := OddNeighbors.odd G p.data j.property.2 ha rfl
  have x := oddV G p q ha u
  have y := oddV G p q b v
  have z := oddV G p q hl w
  have e := cycle G p c x y z
  have d := orthogonal G p h q j b hl ((GradedForm.sym G p q j v w).trans n)
  have f := orthogonal G p h q j hl ha m
  have r := GradedForm.negative G p h q j ha u v
  rw [g,one_smul] at r
  have t := FourCycle.vanish _ c (Submodule.mem_sup_left r) z
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at t
  rw [vanish G p h q b c hl _ _ d,vanish G p h q hl c ha _ _ f,
    zero_lie,zero_lie,add_zero,add_zero,t,FourCycle.vanish _ c (Submodule.mem_sup_left d) x,
    FourCycle.vanish _ c (Submodule.mem_sup_left f) y,add_zero,add_zero,add_comm] at e
  exact e

end LieCharTwo.FourValues
