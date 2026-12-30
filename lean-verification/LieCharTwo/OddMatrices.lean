import LieCharTwo.OddShifts

namespace LieCharTwo.OddMatrices

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts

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

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem part (hx : x ∈ U₂) (hw : x ∈ W b) : ∃ c : k, x = c • (r b : L) := by
  have t : proj p.internal b x ∈ k ∙ r b := (member p.internal hx b).1
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp t
  exact ⟨c,((congrArg (fun u : W b => (u : L)) e).trans (WeightBlocks.self p.internal hw)).symm⟩

include ha in
theorem scalar (hb : G.χ b t = 0) (hy : y ∈ Y₀) (hw : y ∈ W b) :
    ∃ c : k, ∀ u : range (N i), ⁅⁅y,high G p q j⁆,V G p q a u⁆ = Z G p q (b+(j.val+a)) (c • u) := by
  have t₁ := OddRelations.yu G p y hy (high G p q j) (high_mem G p q j)
  have t₂ := G.close b j.val y hw (high G p q j) ((W j.val).smul_mem (q.c j) (r j.val).property)
  obtain ⟨c,f⟩ := part G p t₁ t₂
  by_cases n : b+j.val = 0
  · rw [n,p.zero,Submodule.coe_zero,smul_zero] at f
    exact ⟨0,fun u => by rw [f,zero_lie,zero_smul,map_zero]⟩
  let l : J G t := ⟨b+j.val,n,by rw [G.add _ p.data.torus.1,hb,j.property.2,zero_add]⟩
  have g : ⁅y,high G p q j⁆ = (c / q.c l) • high G p q l := by
    rw [f,high,smul_smul,div_mul_cancel₀ _ (q.nz l)]
  exact ⟨c / q.c l,fun u => by rw [g,smul_lie,up G p q l ha,map_smul,← add_assoc b]⟩

local notation "E" => range (N i)

def Plus (y : L) (b a : I) (A : End k E) := ∃ c : k, ∀ u : E,
  ⁅y,Z G p q a u⁆ = Z G p q (b+a) (A u + c • u)

def Minus (y : L) (b a : I) (A : End k E) := ∃ c : k, ∀ u : E,
  ⁅y,V G p q a u⁆ - V G p q (b+a) (A u + c • u) ∈ M₁

theorem initial (hb : G.χ b t = 0) (hy : y ∈ Y₀) (hw : y ∈ W b) : ∃ A : End k E, Plus G p q y b i A := by
  let F := (LieAlgebra.ad k L y).comp (Z G p q i)
  have ht (u : E) : F u ∈ range (Z G p q (b+i)) := by
    rw [OddAtlas.onto G p q (odd G p.data hb p.data.torus.2.1 rfl)]
    exact ⟨ym G p _ hy _ (OddAtlas.mem G p q i u),G.close b i y hw _ (wt G p q p.data.torus.2.1 u)⟩
  let e := LinearEquiv.ofInjective (Z G p q (b+i)) (inj G p q _)
  let H := F.codRestrict (range (Z G p q (b+i))) ht
  refine ⟨e.symm.toLinearMap.comp H,0,fun u => ?_⟩
  rw [zero_smul,add_zero]
  have g := congrArg Subtype.val (e.apply_symm_apply (H u))
  exact g.symm

include h ha in
theorem link (hb : G.χ b t = 0) (hy : y ∈ Y₀) (hw : y ∈ W b) (A : End k E) : Plus G p q y b (j.val+a) A ↔ Minus G p q y b a A := by
  obtain ⟨c,e⟩ := scalar G p q j ha hb hy hw
  have g := odd G p.data hb ha rfl
  have l (u : E) : ⁅high G p q j,⁅y,V G p q a u⁆⁆ = ⁅y,Z G p q (j.val+a) u⁆ - Z G p q (b+(j.val+a)) (c • u) := by
    rw [← up G p q j ha,leibniz_lie y,e,add_sub_cancel_left]
  have t (u w : E) : ⁅y,V G p q a u⁆ - V G p q (b+a) w ∈ M₁ ↔ ⁅y,Z G p q (j.val+a) u⁆ = Z G p q (b+(j.val+a)) (w + c • u) := by
    have g₁ : V G p q a u ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q ha u),ha])
    have g₂ : V G p q (b+a) w ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q g w),g])
    rw [← test G p h q j (Submodule.sub_mem _ (so _ ((OddLayers.sub G p).2.1 hy) _ g₁) g₂),
      lie_sub,l,up G p q j g,add_left_comm j.val b,sub_eq_zero,sub_eq_iff_eq_add,map_add]
  constructor
  · rintro ⟨d,r⟩
    refine ⟨d-c,fun u => (t _ _).mpr ?_⟩
    rw [add_assoc,← add_smul,sub_add_cancel,r]
  rintro ⟨d,r⟩
  exact ⟨d+c,fun u => by rw [add_smul,← add_assoc (A u)]; exact (t _ _).mp (r u)⟩

omit [FiniteDimensional k L] in
include p ha in
theorem path : ∃ u v : J G t, u.val+(v.val+i) = a := by
  obtain ⟨v,w,n⟩ := OddTransport.pair G p
  have l := line (show Pair v.val w.val from ⟨v.property.1,w.property.1,n⟩) rfl
  let o : J G t := ⟨v.val+w.val,l.1.2.1,by rw [G.add _ p.data.torus.1,v.property.2,w.property.2,zero_add]⟩
  have ht : G.χ (a+i) t = 0 := by rw [G.add _ p.data.torus.1,ha,p.data.torus.2.1,PencilElimination.twice (k := k)]
  suffices ∃ u v : J G t, u.val+v.val = a+i by
    obtain ⟨u,v,e⟩ := this
    exact ⟨u,v,by rw [← add_assoc,e,add_assoc,PencilSwitch.cancel,add_zero]⟩
  rcases cover G p v w n ht with e|e|e|e
  · exact ⟨v,v,(PencilSwitch.cancel _).trans e.symm⟩
  · exact ⟨w,o,l.2.2.1.trans e.symm⟩
  · exact ⟨v,o,l.2.2.2.2.trans e.symm⟩
  exact ⟨v,w,e.symm⟩

include h in
theorem common (hb : G.χ b t = 0) (hy : y ∈ Y₀) (hw : y ∈ W b) :
    ∃ A : End k E, ∀ a, G.χ a t = 1 → Plus G p q y b a A ∧ Minus G p q y b a A := by
  obtain ⟨A,m⟩ := initial G p q hb hy hw
  have all (a : I) (ha : G.χ a t = 1) : Plus G p q y b a A := by
    obtain ⟨u,v,e⟩ := path G p ha
    have g := odd G p.data v.property.2 p.data.torus.2.1 rfl
    have t := link G p h q v g hb hy hw A
    rw [← add_assoc,PencilSwitch.cancel,zero_add] at t
    rw [← e]
    exact (link G p h q u g hb hy hw A).mpr (t.mp m)
  exact ⟨A,fun a ha => ⟨all a ha,(link G p h q q.o ha hb hy hw A).mp
    (all _ (odd G p.data q.o.property.2 ha rfl))⟩⟩

end LieCharTwo.OddMatrices
