import LieCharTwo.GradedScale

namespace LieCharTwo.GradedDerived

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix GradedRep GradedAction GradedEven GradedOuter GradedScale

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

noncomputable def target (s : DirectSum.IsInternal W) (t w : L) : Submodule k L where
  carrier := {x | (WeightBlocks.proj s 0 x : L) ∈ (k ∙ t ⊔ k ∙ w : Submodule k L)}
  zero_mem' := by simp [WeightBlocks.zero]
  add_mem' := by
    intro x y a b
    simp only [Set.mem_ofPred_eq] at *
    rw [WeightBlocks.add,Submodule.coe_add]
    exact Submodule.add_mem _ a b
  smul_mem' := by
    intro c x h
    have g : WeightBlocks.proj s 0 (c • x) = c • WeightBlocks.proj s 0 x := by
      let := DirectSum.IsInternal.chooseDecomposition W s
      dsimp only [WeightBlocks.proj]
      rw [DirectSum.decompose_smul]
      rfl
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [g,Submodule.coe_smul_of_tower]
    exact Submodule.smul_mem _ c h

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem reduce (hx : x ∈ W a) (hy : y ∈ W b) (e : a = b → ⁅x,y⁆ ∈ (k ∙ t ⊔ k ∙ w : Submodule k L)) :
    ⁅x,y⁆ ∈ target p.internal t w := by
  change (WeightBlocks.proj p.internal 0 ⁅x,y⁆ : L) ∈ (k ∙ t ⊔ k ∙ w : Submodule k L)
  by_cases n : a = b
  · subst b; rw [WeightBlocks.self p.internal (PencilSwitch.same G hx hy)]; exact e rfl
  rw [WeightBlocks.other p.internal (G.close _ _ _ hx _ hy) (fun f => n (add_right_cancel (f.trans (PencilSwitch.cancel _).symm)))]
  exact Submodule.zero_mem _

include h d₀ in
theorem middle : Rel Y₀ Y₀ (target p.internal t w) := by
  apply on_blocks (W := W)
  intro a ha x hx b hb y hy
  apply reduce G p x.property y.property
  rintro rfl
  by_cases n : a = 0
  · subst a
    have g := G.add _ x.property 0 0
    rw [zero_add,PencilElimination.twice (k := k)] at g
    rw [G.act _ x.property _ _ y.property,g,zero_smul]
    exact Submodule.zero_mem _
  let l : J G t := ⟨a,n,ha⟩
  have u : (x : L) ∈ Y₀ := WeightBlocks.inside ha x hx
  have v : (y : L) ∈ Y₀ := WeightBlocks.inside ha y hy
  obtain ⟨D,⟨d,r⟩,_⟩ := GradedRep.complete G p h q l u x.property
  obtain ⟨F,⟨c,s⟩,_⟩ := GradedRep.complete G p h q l v y.property
  obtain ⟨f⟩ := SymplecticFour.make β (GradedForm.nondeg G p h q j) (alternating G p h q j) (GradedForm.sym G p q j) p.rank
  rw [space G p q j d₀ l] at c d
  obtain ⟨z,e,_⟩ := GradedScale.same G p h q j d₀ f d l r c s
  exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨z,e.symm⟩)

include q in
theorem extreme : Rel U₂ S (target p.internal t w) := by
  rw [(identify G p.internal p.data.torus).1,← WeightBlocks.full]
  apply on_blocks (W := W)
  intro a ha x hx b _ y _
  apply reduce G p x.property y.property
  rintro rfl
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Submodule.coe_smul_of_tower,smul_lie]
  by_cases n : a = 0
  · subst a; rw [p.zero,Submodule.coe_zero,zero_lie,smul_zero]; exact Submodule.zero_mem _
  let l : J G t := ⟨a,n,ha⟩
  obtain ⟨d,e⟩ := axis G p q l y.property
  have z : (r a : L) = (q.c l)⁻¹ • high G p q l := (inv_smul_smul₀ (q.nz l) (r a : L)).symm
  rw [z,smul_lie,e]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr ⟨d,rfl⟩)))

include h d₀ in
theorem oddPair : Rel O M₁ (target p.internal t w) := by
  rw [(identify G p.internal p.data.torus).2.1,← WeightBlocks.full]
  apply on_blocks (W := W)
  intro a ha x _ b hb y hy
  apply reduce G p x.property y.property
  rintro rfl
  have z := OddLayers.val G p ha
  have t₁ : (y : L) ∈ M₁ := WeightBlocks.inside ha y hy
  obtain ⟨v,e⟩ := (show (y : L) ∈ range (Z G p q a) by rw [OddAtlas.onto G p q z]; exact ⟨t₁,y.property⟩)
  obtain ⟨u,g,_⟩ := coordinates G p h q z x.property
  have m := GradedForm.same G p g t₁ ((W a).sub_mem x.property (vwt G p q z u)) y.property
  rw [sub_lie,sub_eq_zero,← e] at m
  rw [← e,m,show ⁅V G p q a u,Z G p q a v⁆ = H G p q u v a from rfl,GradedLabels.diagonal G p q j z u v d₀]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
    (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)))

noncomputable def degreeZero (i : I) (N : ∀ j, End k (W j)) (t : L) (r : ∀ j, W j) :=
  product (U G t r) (eig t (0 : k)) ⊔ product (eig t (1 : k)) (M G N t) ⊔ product (Y G i t r) (Y G i t r)

include h d₀ in
theorem toral : degreeZero G i N t r ⊓ W 0 = (k ∙ t ⊔ k ∙ w : Submodule k L) := by
  apply le_antisymm
  · have g : degreeZero G i N t r ≤ target p.internal t w :=
      sup_le (sup_le (OddProducts.span.mpr (extreme G p q)) (OddProducts.span.mpr (oddPair G p h q j d₀)))
        (OddProducts.span.mpr (middle G p h q j d₀))
    intro x hx
    have a : (WeightBlocks.proj p.internal 0 x : L) ∈ (k ∙ t ⊔ k ∙ w : Submodule k L) := g hx.1
    rwa [WeightBlocks.self p.internal hx.2] at a
  apply sup_le
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    refine ⟨Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ?_)),p.data.torus.1⟩
    exact ⟨_,high_mem G p q j,_,low_mem G p q j,OddShifts.dual G p h q j⟩
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  obtain ⟨f⟩ := SymplecticFour.make β (GradedForm.nondeg G p h q j) (alternating G p h q j) (GradedForm.sym G p q j) p.rank
  have a := p.data.torus.2.1
  have z : V G p q i f.x ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q a f.x),a])
  have t := GradedLabels.diagonal G p q j a f.x f.y d₀
  rw [d₀.zero,zero_smul,add_zero,f.xy,one_smul] at t
  exact ⟨Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨_,z,_,OddAtlas.mem G p q i f.y,t⟩)),d₀.tor⟩

include h d₀ in
theorem dimension : finrank k (degreeZero G i N t r ⊓ W 0 : Submodule k L) = 2 := by
  have t₀ : t ≠ 0 := by
    intro e
    have g := p.data.torus.2.1
    rw [e,map_zero] at g
    exact zero_ne_one g
  have w₀ : w ≠ 0 := by
    intro e
    have g := d₀.unit
    rw [e,map_zero] at g
    exact zero_ne_one g
  have b : (k ∙ t ⊓ k ∙ w : Submodule k L) = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp hx.1
    obtain ⟨d,a⟩ := Submodule.mem_span_singleton.mp hx.2
    have z := congrArg (G.χ i) (e.trans a.symm)
    rw [map_smul,map_smul,d₀.zero,p.data.torus.2.1,smul_zero,smul_eq_mul,mul_one] at z
    show x = 0
    rw [← e,z,zero_smul]
  have t := Submodule.finrank_sup_add_finrank_inf_eq (k ∙ t) (k ∙ w)
  rw [b,finrank_bot,add_zero,finrank_span_singleton t₀,finrank_span_singleton w₀] at t
  rw [toral G p h q j d₀,t]

include h d₀ in
theorem proper : ¬ W 0 ≤ degreeZero G i N t r := by
  intro e
  have d := dimension G p h q j d₀
  rw [inf_eq_right.mpr e,p.tor] at d
  contradiction

include d₀ in
theorem nonzero (n : a ≠ 0) (hx : x ∈ W a) : ∃ z ∈ W 0, ⁅z,x⁆ = x := by
  rcases SpecialSizes.values G p.data.torus a with h|h
  · let l : J G t := ⟨a,n,h⟩
    refine ⟨(G.χ a w)⁻¹ • w,(W 0).smul_mem _ d₀.tor,?_⟩
    rw [smul_lie,G.act _ d₀.tor _ _ hx,inv_smul_smul₀ (d₀.nz l)]
  exact ⟨t,p.data.torus.1,by rw [G.act _ p.data.torus.1 _ _ hx,h,one_smul]⟩

end LieCharTwo.GradedDerived
