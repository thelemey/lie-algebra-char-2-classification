import LieCharTwo.GradedAlt
import LieCharTwo.SymplecticSix

namespace LieCharTwo.GradedRep

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix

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

local notation "β" => B G p q j
variable {w : L} (d₀ : Label G p q j w)

structure Rep (D : End k E) (y : L) : Prop where
  inside : y ∈ Y₀
  wt : y ∈ W j.val
  act : ∀ u : E, ⁅y,Z G p q i u⁆ = Z G p q (j.val+i) (D u)

def Edge (w : L) (f : Frame β) (D : End k E) (y : L) : Prop :=
  ∀ l m : J G t, m.val = l.val+j.val → ⁅high G p q l,y⁆ = (G.χ m.val w * tau β f D) • high G p q m

variable {D F : End k (range (N i))}

theorem pair : Rep G p q j (phi β u v) (cross G p q j i u v) :=
  ⟨GradedWedge.inside G p q j p.data.torus.2.1 u v,GradedWedge.weight G p q j p.data.torus.2.1 u v,
    GradedWedge.action G p q j p.data.torus.2.1 u v⟩

set_option maxHeartbeats 800000 in
include h d₀ in
theorem realize (f : SymplecticFour.Frame β) {D : End k E} (hd : D ∈ operators β) : ∃ y, Rep G p q j D y ∧ Edge G p q j w f D y := by
  rw [← SymplecticSix.span β (GradedForm.nondeg G p h q j) p.rank] at hd
  induction hd using Submodule.span_induction with
  | mem D g =>
    obtain ⟨u,v,rfl⟩ := g
    refine ⟨_,pair G p q j u v,fun l m e => ?_⟩
    rw [coefficient G p q j p.data.torus.2.1 u v l m e,d₀.scale,
      SymplecticFour.trace β (alternating G p h q j) (GradedForm.sym G p q j) p.rank f]
  | zero =>
    exact ⟨0,⟨Submodule.zero_mem _,Submodule.zero_mem _,fun u => by simp⟩,by intro l m e; simp⟩
  | add D F _ _ a b =>
    obtain ⟨x,g,s⟩ := a
    obtain ⟨y,h,t⟩ := b
    refine ⟨x+y,⟨Submodule.add_mem _ g.inside h.inside,Submodule.add_mem _ g.wt h.wt,fun u => ?_⟩,fun l m e => ?_⟩
    · rw [add_lie,g.act,h.act,LinearMap.add_apply,map_add]
    rw [lie_add,s l m e,t l m e,map_add,mul_add,add_smul]
  | smul c D _ a =>
    obtain ⟨x,g,s⟩ := a
    refine ⟨c • x,⟨Submodule.smul_mem _ c g.inside,Submodule.smul_mem _ c g.wt,fun u => ?_⟩,fun l m e => ?_⟩
    · rw [smul_lie,g.act,LinearMap.smul_apply,map_smul]
    rw [lie_smul,s l m e,smul_smul,map_smul,smul_eq_mul,mul_left_comm]

variable (f : SymplecticFour.Frame (B G p q j))

include h in
theorem unique (hx : Rep G p q j D x) (hy : Rep G p q j D y) : x - y ∈ U₂ := by
  apply GradedAlt.faithful G p h q j p.data.torus.2.1 (Submodule.sub_mem _ hx.inside hy.inside)
    (Submodule.sub_mem _ hx.wt hy.wt)
  intro u
  rw [sub_lie,hx.act,hy.act,sub_self]

include h d₀ in
theorem edge (hd : D ∈ operators β) (hy : Rep G p q j D y) : Edge G p q j w f D y := by
  obtain ⟨x,hx,c⟩ := realize G p h q j d₀ f hd
  intro l m e
  have t : ⁅high G p q l,x-y⁆ = 0 := uu G p _ (high_mem G p q l) _ (unique G p h q j hx hy)
  rw [lie_sub,sub_eq_zero,c l m e] at t
  exact t.symm

local notation "C" => (Y₀ ⊓ W j.val : Submodule k L)

include h in
theorem complete (hy : y ∈ Y₀) (hw : y ∈ W j.val) : ∃! D : End k E, D ∈ operators β ∧ Rep G p q j D y := by
  obtain ⟨w,a⟩ := label G p h q j
  obtain ⟨f⟩ := SymplecticFour.make β (GradedForm.nondeg G p h q j) (alternating G p h q j) (GradedForm.sym G p q j) p.rank
  let R := rho G p q j i
  let A : operators β →ₗ[k] E →ₗ[k] L :=
    { toFun := fun D => (Z G p q (j.val+i)).comp D.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have ai : Function.Injective A := by
    intro D F e
    exact Subtype.ext (LinearMap.ext fun u => OddAtlas.inj G p q _ (LinearMap.congr_fun e u))
  have eq : range A = range R := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨D,rfl⟩
      obtain ⟨x,hx,_⟩ := realize G p h q j a f D.property
      exact ⟨⟨x,hx.inside,hx.wt⟩,LinearMap.ext hx.act⟩
    rw [LinearMap.finrank_range_of_inj ai,SymplecticSix.size β (GradedForm.nondeg G p h q j) p.rank]
    have r := R.finrank_range_add_finrank_ker
    have g : ker R = k ∙ (⟨high G p q j,GradedAlt.member G p q j⟩ : C) := GradedAlt.kernel G p h q j p.data.torus.2.1
    rw [g,finrank_span_singleton (fun e => nz G p h q j (congrArg Subtype.val e)),GradedAlt.dim G p j] at r
    omega
  obtain ⟨D,e⟩ := (show R ⟨y,hy,hw⟩ ∈ range A by rw [eq]; exact mem_range_self R _)
  refine ⟨D.val,⟨D.property,hy,hw,fun u => LinearMap.congr_fun e.symm u⟩,?_⟩
  rintro F ⟨hf,s⟩
  exact congrArg Subtype.val (ai (show A ⟨F,hf⟩ = A D by rw [e]; exact LinearMap.ext (fun u => (s.act u).symm)))

end LieCharTwo.GradedRep
