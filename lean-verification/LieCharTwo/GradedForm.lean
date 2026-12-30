import LieCharTwo.GradedPair

namespace LieCharTwo.GradedForm

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair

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

noncomputable def B : LinearMap.BilinForm k E :=
  LinearMap.mk₂ k (fun u v : E => G.χ j.val (H G p q u v i))
    (by intros; simp only [H,map_add,add_lie]) (by intros; simp only [H,map_smul,smul_lie])
    (by intros; simp only [H,map_add,lie_add]) (by intros; simp only [H,map_smul,lie_smul])

theorem sym : B G p q j u v = B G p q j v u := GradedPair.symmetric G p q p.data.torus.2.1 u v j

include ha in
theorem eval : G.χ j.val (H G p q u v a) = B G p q j u v :=
  GradedPair.uniform G p q ha u v p.data.torus.2.1 j

include p in
theorem same (hx : x ∈ M₁) (hy : y ∈ M₁) (a : x ∈ W b) (c : y ∈ W b) : ⁅x,y⁆ = 0 := by
  obtain ⟨d,e⟩ := OddMatrices.part G p (mm G p _ hx _ hy) (PencilSwitch.same G a c)
  rw [e,p.zero,Submodule.coe_zero,smul_zero]

include h in
theorem dual (nv : v ≠ 0) : ∃ u, B G p q j u v = 1 := by
  have t := p.data.torus.2.1
  let w : W i := ⟨Z G p q i v,OddAtlas.wt G p q t v⟩
  have nw : w ≠ 0 := by
    intro e
    apply nv
    apply OddAtlas.inj G p q i
    rw [map_zero]
    exact congrArg Subtype.val e
  obtain ⟨x,g⟩ := CentralWitness.dual _ (p.data.nd j.val (even G p.data j.property.1 j.property.2).1) w nw
  obtain ⟨u,hu,_⟩ := OddShifts.coordinates G p h q t x.property
  have eq := same G p hu (OddAtlas.mem G p q i v) ((W i).sub_mem x.property (vwt G p q t u)) w.property
  rw [sub_lie,sub_eq_zero] at eq
  refine ⟨u,?_⟩
  change G.χ j.val ⁅V G p q i u,Z G p q i v⁆ = 1
  rw [← eq,← lie_skew,map_neg,PencilTable.minus]
  exact g

include h in
theorem nondeg : (B G p q j).Nondegenerate := by
  have r (v : E) (hv : ∀ u, B G p q j u v = 0) : v = 0 := by
    by_contra n
    obtain ⟨u,e⟩ := dual G p h q j v n
    exact zero_ne_one ((hv u).symm.trans e)
  exact ⟨fun u a => r u (fun v => (sym G p q j v u).trans (a v)),r⟩

include ha in
theorem positive : ⁅Z G p q (j.val+a) u,Z G p q a v⁆ = B G p q j u v • high G p q j := by
  have e : ⁅high G p q j,Z G p q a v⁆ = 0 := um G p _ (high_mem G p q j) _ (OddAtlas.mem G p q a v)
  have t := leibniz_lie (high G p q j) (V G p q a u) (Z G p q a v)
  rw [e,lie_zero,add_zero,up G p q j ha,← lie_skew,← neg_one_smul k,PencilTable.minus,one_smul] at t
  have hw : high G p q j ∈ W j.val := (W j.val).smul_mem _ (r j.val).property
  exact t.symm.trans ((G.act _ (GradedPair.tor G p q ha u v) j.val _ hw).trans
    (by rw [eval G p q j ha u v]))

theorem testY (hx : x ∈ W j.val) : x ∈ Y₀ ↔ ⁅high G p q j,x⁆ = 0 := by
  obtain ⟨w,z,m,e⟩ := p.mark j.val j.property.1 j.property.2
  have t : x ∈ Y₀ ↔ (⟨x,hx⟩ : W j.val) ∈ OddStabilizer.Y G i (r j.val) := by
    constructor
    · intro hy
      have a : proj p.internal j.val x = ⟨x,hx⟩ := Subtype.ext (WeightBlocks.self p.internal hx)
      exact a ▸ (member p.internal hy j.val).1
    exact fun h => inside j.property.2 ⟨x,hx⟩ h
  rw [t,e,OddStabilizer.mem G p.data m,high,e,smul_lie,smul_eq_zero,or_iff_right (q.nz j)]

include h ha in
theorem negative : ⁅V G p q a u,V G p q (j.val+a) v⁆ - B G p q j u v • low G p q j ∈ Y₀ := by
  have b := odd G p.data j.property.2 ha rfl
  have l := G.close _ _ _ (vwt G p q ha u) _ (vwt G p q b v)
  rw [add_left_comm,PencilSwitch.cancel,add_zero] at l
  have m : low G p q j ∈ W j.val := (W j.val).smul_mem _ (X j).property
  apply (testY G p q j ((W j.val).sub_mem l ((W j.val).smul_mem _ m))).mpr
  obtain ⟨c,e⟩ := axis G p q j l
  rw [lie_sub,e,lie_smul,OddShifts.dual G p h q j]
  rw [leibniz_lie,up G p q j ha,up G p q j b,← add_assoc,PencilSwitch.cancel,zero_add,
    ← lie_skew (Z G p q (j.val+a) u),← neg_one_smul k,PencilTable.minus,one_smul] at e
  change H G p q v u (j.val+a) + H G p q u v a = c • t at e
  have g := congrArg (G.χ a) e
  have f := G.add _ (GradedPair.tor G p q b v u) j.val (j.val+a)
  rw [← add_assoc,PencilSwitch.cancel,zero_add,GradedPair.van G p q b v u,add_zero,eval G p q j b v u] at f
  rw [map_add,GradedPair.van G p q ha u v,add_zero,f,sym G p q j v u,map_smul,ha,smul_eq_mul,mul_one] at g
  rw [g,sub_self]

end LieCharTwo.GradedForm
