import LieCharTwo.GradedSix
import LieCharTwo.GradedWedge

namespace LieCharTwo.GradedAlt

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge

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
variable (u v : range (N i))

local notation "C" => (Y₀ ⊓ W j.val : Submodule k L)

omit [CharP k 2] in
include p in
theorem dim : finrank k C = 7 := by
  obtain ⟨x,y,m,e⟩ := p.mark j.val j.property.1 j.property.2
  have t : C = (OddStabilizer.Y G i (r j.val)).map (W j.val).subtype := by
    apply le_antisymm
    · intro z hz
      exact ⟨proj p.internal j.val z,(member p.internal hz.1 j.val).1,WeightBlocks.self p.internal hz.2⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨WeightBlocks.inside j.property.2 z hz,z.property⟩
  rw [t,← (Submodule.equivMapOfInjective (W j.val).subtype (W j.val).subtype_injective _).finrank_eq,
    e,OddStabilizer.dim G m]

include h in
theorem nz : high G p q j ≠ 0 := by
  intro e
  have g := OddShifts.dual G p h q j
  rw [e,zero_lie] at g
  have t := p.data.torus.2.1
  rw [← g,map_zero] at t
  exact zero_ne_one t

noncomputable def rho (a : I) : C →ₗ[k] E →ₗ[k] L :=
  LinearMap.mk₂ k (fun y w => ⁅(y : L),Z G p q a w⁆)
    (by intros; simp only [Submodule.coe_add,add_lie]) (by intros; simp only [Submodule.coe_smul_of_tower,smul_lie])
    (by intros; simp only [map_add,lie_add]) (by intros; simp only [map_smul,lie_smul])

theorem member : high G p q j ∈ C :=
  ⟨(OddLayers.sub G p).1 (high_mem G p q j),(W j.val).smul_mem _ (r j.val).property⟩

include h ha in
theorem kernel : ker (rho G p q j a) = k ∙ (⟨high G p q j,member G p q j⟩ : C) := by
  apply GradedSix.kernel (B G p q j) (GradedForm.nondeg G p h q j) p.rank _ (Z G p q (j.val+a))
    (OddAtlas.inj G p q _) _ (dim G p j) _ (fun e => nz G p h q j (congrArg Subtype.val e))
  · apply LinearMap.ext
    intro w
    exact um G p _ (high_mem G p q j) _ (OddAtlas.mem G p q a w)
  intro x y
  exact ⟨⟨cross G p q j a x y,GradedWedge.inside G p q j ha x y,weight G p q j ha x y⟩,
    GradedWedge.action G p q j ha x y⟩

include h ha in
theorem faithful (hx : x ∈ Y₀) (hw : x ∈ W j.val) (g : ∀ w, ⁅x,Z G p q a w⁆ = 0) : x ∈ U₂ := by
  have z : (⟨x,hx,hw⟩ : C) ∈ ker (rho G p q j a) := mem_ker.mpr (LinearMap.ext g)
  rw [kernel G p h q j ha] at z
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp z
  have t : c • high G p q j = x := congrArg (fun x : C => (x : L)) e
  exact t ▸ (U₂).smul_mem c (high_mem G p q j)

include h ha in
theorem repeated : cross G p q j a u u ∈ U₂ := by
  apply faithful G p h q j ha (GradedWedge.inside G p q j ha u u) (weight G p q j ha u u)
  intro w
  rw [GradedWedge.action G p q j ha,PencilElimination.twice (k := k),map_zero]

include h in
theorem alternating : (B G p q j).IsAlt := by
  obtain ⟨l,m,n⟩ := OddTransport.pair G p
  have g : ∃ l : J G t, l.val ≠ j.val := by
    by_cases e : l.val = j.val
    · exact ⟨m,fun f => n (e.trans f.symm)⟩
    exact ⟨l,e⟩
  obtain ⟨l,n⟩ := g
  let m : J G t := ⟨l.val+j.val,(line (show Pair l.val j.val from ⟨l.property.1,j.property.1,n⟩) rfl).1.2.1,
    by rw [G.add _ p.data.torus.1,l.property.2,j.property.2,zero_add]⟩
  intro u
  have a := p.data.torus.2.1
  have e : j.val = l.val+m.val := by change j.val = l.val+(l.val+j.val); rw [← add_assoc,PencilSwitch.cancel,zero_add]
  have w : ⁅high G p q l,cross G p q m i u u⁆ = 0 := uu G p _ (high_mem G p q l) _ (repeated G p h q m a u)
  rw [coefficient G p q m a u u l j e] at w
  exact (smul_eq_zero.mp w).resolve_right (nz G p h q j)

end LieCharTwo.GradedAlt
