import LieCharTwo.FirstPolar
import LieCharTwo.FourShift

namespace LieCharTwo.FirstClass

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels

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

/-- The diagonal of the matrix in (3), evaluated by the mixed bracket, before dividing by L_j. -/
noncomputable def slot (a : I) : C2 k L →ₗ[k] E → k where
  toFun C := FirstPolar.diag (FirstPolar.pairing (G.χ j.val) ((C (low G p q j)).comp (V G p q a))
    (Z G p q (j.val+a)))
  map_add' C D := by
    funext u
    simp only [FirstPolar.diag,FirstPolar.value,comp_apply,LinearMap.add_apply,add_lie,map_add,Pi.add_apply]
  map_smul' c C := by
    funext u
    simp only [FirstPolar.diag,FirstPolar.value,comp_apply,LinearMap.smul_apply,smul_lie,map_smul,
      RingHom.id_apply,Pi.smul_apply]

theorem eval (C : C2 k L) (u : E) :
    slot G p q j a C u = G.χ j.val ⁅C (low G p q j) (V G p q a u),Z G p q (j.val+a) u⁆ := rfl

theorem low_wt : low G p q j ∈ W j.val := (W j.val).smul_mem _ (X j).property

theorem high_wt : high G p q j ∈ W j.val := (W j.val).smul_mem _ (r j.val).property

include ha in
theorem nested (hx : x ∈ W j.val) (u v : E) :
    ⁅V G p q a u,⁅x,V G p q a v⁆⁆ ∈ W j.val := by
  have g := G.close _ _ _ (vwt G p q ha u) _ (G.close _ _ _ hx _ (vwt G p q ha v))
  rwa [add_left_comm,PencilSwitch.cancel,add_zero] at g

include h ha in
theorem polar (u v : E) :
    FirstPolar.pol (slot G p q j a A) u v = G.χ j.val ⁅V G p q a u,V G p q a v⁆ := by
  have d : ⁅⁅low G p q j,high G p q j⁆,V G p q a v⁆ = V G p q a v := by
    rw [← lie_skew (low G p q j),OddShifts.dual G p h,neg_lie,OddMoves.act (oddV G p q ha v),
      ← neg_one_smul k,PencilTable.minus,one_smul]
  have e := FirstPolar.jacobi (G.χ j.val) _ _ _ _ d
    (PencilSwitch.diag G (low_wt G p q j) (nested G p q j ha (high_wt G p q j) u v))
    (PencilSwitch.diag G (high_wt G p q j) (nested G p q j ha (low_wt G p q j) u v))
  rw [up G p q j ha,up G p q j ha] at e
  change FirstPolar.pol (FirstPolar.diag (FirstPolar.pairing (G.χ j.val)
    ((A (low G p q j)).comp (V G p q a)) (Z G p q (j.val+a)))) u v = _
  rw [FirstPolar.diagonal]
  exact e

variable (l : J G t) (w : L)

noncomputable def Q (a : I) : C2 k L →ₗ[k] E → k :=
  slot G p q j a + (G.χ l.val w)⁻¹ • slot G p q l a

include h ha in
theorem formula (u v : E) :
    FirstPolar.pol (Q G p q j l w a A) u v =
      G.χ j.val ⁅V G p q a u,V G p q a v⁆ + (G.χ l.val w)⁻¹ * G.χ l.val ⁅V G p q a u,V G p q a v⁆ := by
  rw [Q,LinearMap.add_apply,LinearMap.smul_apply,FirstPolar.add,FirstPolar.scale,
    polar G p h q j ha,polar G p h q l ha]

end LieCharTwo.FirstClass
