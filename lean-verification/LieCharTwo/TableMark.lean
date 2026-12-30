import LieCharTwo.MarkedFour
import LieCharTwo.ScaleForm
import LieCharTwo.FirstRank

namespace LieCharTwo.TableMark

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight GradedTable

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

variable (l : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w) (ne : j.val ≠ l.val)

theorem diagonal (w : L) (a : I) (D : C2 k L) :
    ∃ R : LinearMap.BilinForm k E, Q G p q j l w a D = FirstPolar.diag R := by
  let R (m : J G t) := FirstPolar.pairing (G.χ m.val) ((D (x₁ m)).comp (V₁ a)) (Z₁ (m.val+a))
  exact ⟨R j + (G.χ l.val w)⁻¹ • R l,rfl⟩

set_option maxHeartbeats 1500000

include h T ne in
theorem mark : MarkedFour.Mark (B G p q j) (Q G p q j l w (j.val+i) A) := by
  have b := OddNeighbors.odd G p.data j.property.2 p.data.torus.2.1 rfl
  obtain ⟨c,e⟩ := ScaleForm.polar G p h q j b l T ne
  refine ⟨p.rank,T.nd,T.alt,GradedForm.sym G p q j,diagonal G p q j l w _ A,c,?_,e⟩
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide : 0 < finrank k E)
  obtain ⟨u,nu⟩ := exists_ne (0 : E)
  intro z
  apply nu
  apply (FirstRank.rank_four G p h q j T.label l (fun r => ne (congrArg Subtype.val r))).2
  intro v
  rw [e,z,zero_mul]

end LieCharTwo.TableMark
