import LieCharTwo.OddFiltration
import LieCharTwo.OddInvolutions

namespace LieCharTwo.OddMoves

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

abbrev J (G : Grading W) (t : L) := {j : I // j ≠ 0 ∧ G.χ j t = 0}

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)
  (u v w : J G t)

include p in
theorem dual : ∃ X : ∀ j : J G t, W j.val, ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t := by
  apply Classical.axiomOfChoice (r := fun (j : J G t) (w : W j.val) => ⁅(r j.val : L),(w : L)⁆ = t)
  intro j
  obtain ⟨x,y,m,e⟩ := p.mark j.val j.property.1 j.property.2
  exact ⟨y,by rw [e]; exact OddLine.dual G p.data m⟩

omit [CharP k 2] [FiniteDimensional k L] in
theorem pos : (r u.val : L) ∈ U₂ := inside (A := fun j => k ∙ r j) (P := fun j => G.χ j t = 0)
  u.property.2 _ (Submodule.mem_span_singleton_self _)

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem neg (X : ∀ j : J G t, W j.val) : (X u : L) ∈ S :=
  SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (X u).property,u.property.2])

omit [CharP k 2] [FiniteDimensional k L] in
theorem act {z : L} (hz : z ∈ O) : ⁅t,z⁆ = z := by rw [SpecialSizes.mem.mp hz,one_smul]

noncomputable def D (p : Layers G i N d t r) (X : ∀ j : J G t, W j.val) (u v : J G t) : End k M₁ :=
  ((LieAlgebra.ad k L (r u.val)).comp (LieAlgebra.ad k L (X v))).restrict
    (fun _ hz => uo G p _ (pos G u) _ (so _ (neg G p v X) _ ((OddLayers.sub G p).2.2 hz)))

include p in
theorem formula (z : M₁) : (D G p X u v z : L) = ⁅⁅(r u.val : L),(X v : L)⁆,(z : L)⁆ := by
  change ⁅(r u.val : L),⁅(X v : L),(z : L)⁆⁆ = _
  have a : ⁅(r u.val : L),(z : L)⁆ = 0 := um G p _ (pos G u) _ z.property
  rw [leibniz_lie,a,lie_zero,add_zero]

include p h in
theorem diag : D G p X u u = 1 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [formula,h]
  exact act ((OddLayers.sub G p).2.2 z.property)

include p h in
theorem reduce (hz : x ∈ O) : ⁅(r u.val : L),⁅(X v : L),⁅(r v.val : L),x⁆⁆⁆ = ⁅(r u.val : L),x⁆ := by
  have t := leibniz_lie (r v.val : L) (X v : L) x
  rw [h,act hz] at t
  have a : ⁅(r u.val : L),⁅(r v.val : L),⁅(X v : L),x⁆⁆⁆ = 0 :=
    um G p _ (pos G u) _ (uo G p _ (pos G v) _ (so _ (neg G p v X) _ hz))
  rw [t,lie_add,add_comm,← eq_neg_iff_add_eq_zero,← neg_one_smul k,PencilTable.minus,one_smul] at a
  exact a

include p h in
theorem comp : D G p X u v * D G p X v w = D G p X u w := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact reduce G p h u v (so _ (neg G p w X) _ ((OddLayers.sub G p).2.2 z.property))

include p h in
theorem square : ∃ c : k, D G p X u v * D G p X u v = c • (1 : End k M₁) := by
  by_cases e : u = v
  · subst v; exact ⟨1,by rw [diag G p h,mul_one,one_smul]⟩
  have jl : Pair u.val v.val := ⟨u.property.1,v.property.1,fun a => e (Subtype.ext a)⟩
  obtain ⟨x,y,m,a⟩ := p.mark u.val u.property.1 u.property.2
  have g : N u.val (r u.val) = 0 := by rw [a,p.data.nil]
  have b := mixed G p.data jl u.property.2 v.property.2 _ g (X v)
  have c := (row G p.data (line jl rfl).1.2.1 (by rw [G.add _ p.data.torus.1,u.property.2,v.property.2,zero_add]) _ b).2
  change G.sqr ⁅(r u.val : L),(X v : L)⁆ = _ at c
  refine ⟨G.χ i (G.sqr ⁅(r u.val : L),(X v : L)⁆),?_⟩
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (D G p X u v (D G p X u v z) : L) = _
  rw [formula,formula,← G.restricted,c,map_smul,smul_eq_mul,p.data.torus.2.1,mul_one,smul_lie,act ((OddLayers.sub G p).2.2 z.property)]
  rfl

include p h in
theorem normalize [IsAlgClosed k] : ∃ c : J G t → k, (∀ j, c j ≠ 0) ∧ c u = 1 ∧
    (∀ j, (c j • D G p X j u)*(c j • D G p X j u) = 1) ∧
    ∀ j l, (c j • D G p X j u)*(c l • D G p X l u) = (c l • D G p X l u)*(c j • D G p X j u) := by
  have d := (OddLayers.sizes G p).1
  let : Nontrivial M₁ := finrank_pos_iff.mp (by omega : 0 < finrank k M₁)
  exact OddInvolutions.normalize _ (diag G p h) (comp G p h) (square G p h) u

end LieCharTwo.OddMoves
