import LieCharTwo.FirstBoundary
import LieCharTwo.TwoCycle

namespace LieCharTwo.TwoCoords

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
local notation "s₁" => high G p q
local notation "x₁" => low G p q
local notation "Z₁" => Z G p q
local notation "V₁" => V G p q

noncomputable def posCoord (a : I) : L →ₗ[k] E :=
  Classical.choose ((Z₁ a).exists_leftInverse_of_injective (ker_eq_bot.mpr (OddAtlas.inj G p q a)))

theorem pos_left (a : I) (u : E) : posCoord G p q a (Z₁ a u) = u := by
  have t : (posCoord G p q a).comp (Z₁ a) = LinearMap.id :=
    Classical.choose_spec ((Z₁ a).exists_leftInverse_of_injective (ker_eq_bot.mpr (OddAtlas.inj G p q a)))
  rw [← comp_apply,t,id_apply]

include ha in
theorem pos_right (hx : x ∈ W a) (hm : x ∈ M₁) : Z₁ a (posCoord G p q a x) = x := by
  have g : x ∈ range (Z₁ a) := by rw [OddAtlas.onto G p q ha]; exact ⟨hm,hx⟩
  obtain ⟨u,rfl⟩ := g
  rw [pos_left]

noncomputable def coord (a : I) : L →ₗ[k] E :=
  (posCoord G p q (q.o.val+a)).comp ((A (s₁ q.o)).comp ((O).projection S (laws G p).co.symm))

theorem odd (a : I) (hx : x ∈ O) : coord G p q a x = posCoord G p q (q.o.val+a) ⁅s₁ q.o,x⁆ := by
  have h : (O).projection S (laws G p).co.symm x = x :=
    Submodule.projection_apply_left (laws G p).co.symm ⟨x,hx⟩
  rw [coord,comp_apply,comp_apply,h]
  rfl

theorem kill (a : I) (x : L) (hx : x ∈ Y₀ ⊔ M₁) : coord G p q a x = 0 := by
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have g : (O).projection S (laws G p).co.symm y = 0 :=
    Submodule.projection_apply_right (laws G p).co.symm ⟨y,(laws G p).ys hy⟩
  have e : ⁅s₁ q.o,v⁆ = 0 := (laws G p).um _ (high_mem G p q q.o) _ hv
  rw [map_add,odd G p q _ ((laws G p).mo hv),e,map_zero,add_zero,coord,comp_apply,comp_apply,g,
    map_zero,map_zero]

include ha in
theorem left (u : E) : coord G p q a (V₁ a u) = u := by
  rw [odd G p q _ (oddV G p q ha u),up G p q q.o ha,pos_left]

include ha in
theorem read {u : E} (g : x - V₁ a u ∈ M₁) : coord G p q a x = u := by
  have e := kill G p q a _ (Submodule.mem_sup_right g)
  rwa [map_sub,left G p q ha,sub_eq_zero] at e

include h ha in
theorem right (hx : x ∈ W a) : x - V₁ a (coord G p q a x) ∈ M₁ := by
  obtain ⟨u,g,_⟩ := OddShifts.coordinates G p h q ha hx
  rwa [read G p q ha g]

include h ha in
theorem down_read (hx : x ∈ W a) (hm : x ∈ M₁) :
    coord G p q (j.val+a) ⁅x₁ j,x⁆ = posCoord G p q a x := by
  apply read G p q (OddNeighbors.odd G p.data j.property.2 ha rfl)
  have e := down G p h q j ha (posCoord G p q a x)
  rwa [pos_right G p q ha hx hm] at e

variable (C : C2 k L)

noncomputable def mat (a : I) : End k E :=
  (coord G p q (j.val+a)).comp ((C (x₁ j)).comp (V₁ a))

theorem eval (a : I) (u : E) : mat G p q j C a u = coord G p q (j.val+a) (C (x₁ j) (V₁ a u)) := rfl

variable (hc : C ∈ binary (W 0) (fun x => LieAlgebra.ad k L x))

include h ha hc in
theorem residue (u : E) : C (x₁ j) (V₁ a u) - V₁ (j.val+a) (mat G p q j C a u) ∈ M₁ :=
  right G p h q (OddNeighbors.odd G p.data j.property.2 ha rfl)
    (FirstWeight.bilinear G p hc (low_wt G p q j) (vwt G p q ha u))

include h ha hc in
theorem slot_value (u : E) : slot G p q j a C u = B G p q j (mat G p q j C a u) u :=
  FirstBoundary.read_pair G p q j (OddNeighbors.odd G p.data j.property.2 ha rfl) u _
    (FirstWeight.bilinear G p hc (low_wt G p q j) (vwt G p q ha u)) (residue G p h q j ha C hc u)

include h ha hc in
theorem value (l : J G t) {w : L} (d₀ : Label G p q j w) (u : E) :
    Q G p q j l w a C u = B G p q j ((mat G p q j C a + mat G p q l C a) u) u := by
  rw [Q,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    slot_value G p h q j ha C hc,slot_value G p h q l ha C hc,d₀.scale l,inv_mul_cancel_left₀ (d₀.nz l),
    LinearMap.add_apply,map_add,LinearMap.add_apply]

end LieCharTwo.TwoCoords
