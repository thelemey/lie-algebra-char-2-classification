import LieCharTwo.GradedEven

namespace LieCharTwo.GradedOuter

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix GradedRep GradedAction GradedEven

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

variable (f : SymplecticFour.Frame (B G p q j)) {D : End k (range (N i))}
  (hd : D ∈ operators (B G p q j)) (hy : Rep G p q j D y)

variable (l m : J G t)

theorem weight : low G p q j ∈ W j.val := (W j.val).smul_mem _ (X j).property

include h in
theorem identity (e : m.val = j.val+l.val) : Rep G p q m (1 : End k E) ⁅high G p q j,low G p q l⁆ := by
  refine ⟨us G p _ (high_mem G p q j) _ (low_mem G p q l),
    e.symm ▸ G.close _ _ _ (GradedAlt.member G p q j).2 _ (weight G p q l),?_⟩
  intro u
  have a := p.data.torus.2.1
  have g : ⁅high G p q j,Z G p q i u⁆ = 0 := um G p _ (high_mem G p q j) _ (OddAtlas.mem G p q i u)
  have t : ⁅high G p q j,⁅low G p q l,Z G p q i u⁆ - V G p q (l.val+i) u⁆ = 0 :=
    um G p _ (high_mem G p q j) _ (down G p h q l a u)
  rw [lie_sub,sub_eq_zero,up G p q j (odd G p.data l.property.2 a rfl)] at t
  rw [lie_lie,g,lie_zero,sub_zero,t,e,one_apply_eq_self,add_assoc]

include h d₀ hd hy in
theorem against (hx : Rep G p q j (1 : End k E) x) : ⁅y,x⁆ = tau β f D • t := by
  have e : (1 : End k E) ∈ operators β := fun x => alternating G p h q j x
  obtain ⟨c,a,b⟩ := GradedEven.same G p h q j d₀ f hd hy e hx
  erw [matrix,sub_self D,zero_add,SymplecticFour.scalar,zero_smul,add_zero] at b
  have z := congrArg (fun A : End k E => β (A f.x) f.y) b
  simp only [LinearMap.smul_apply,one_apply_eq_self,map_smul,f.xy,smul_eq_mul,mul_one] at z
  rw [a,z]

include h d₀ hd hy in
theorem lower (e : m.val = l.val+j.val) : ⁅y,low G p q l⁆ - (G.χ m.val w * tau β f D) • low G p q m ∈ Y₀ := by
  have a := G.close _ _ _ hy.wt _ (weight G p q l)
  rw [add_comm,← e] at a
  apply (GradedForm.testY G p q m (Submodule.sub_mem _ a (Submodule.smul_mem _ _ (weight G p q m)))).mpr
  have b : l.val = m.val+j.val := by rw [e,add_assoc,PencilSwitch.cancel,add_zero]
  have c : j.val = m.val+l.val := by rw [e,add_right_comm,PencilSwitch.cancel,zero_add]
  have z := against G p h q j d₀ f hd hy (identity G p h q m l j c)
  have a₀ := edge G p h q j d₀ f hd hy m l b
  have s : G.χ m.val w = G.χ l.val w + 1 := by rw [e,G.add _ d₀.tor,d₀.unit]
  rw [lie_sub,leibniz_lie,a₀,smul_lie,z,lie_smul,OddShifts.dual G p h,OddShifts.dual G p h,
    s,add_mul,one_mul,add_smul,sub_self]

include hy in
theorem coincident : ⁅y,low G p q j⁆ ∈ Y₀ :=
  WeightBlocks.inside (SpecialSizes.zero G p.data.torus)
    (⟨_,PencilSwitch.same G hy.wt (weight G p q j)⟩ : W 0) (OddLayers.diagonal G p _)

end LieCharTwo.GradedOuter
