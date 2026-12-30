import LieCharTwo.GradedAction

namespace LieCharTwo.GradedEven

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix GradedRep GradedAction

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

omit [FiniteDimensional k L] in
include k in
theorem plus {A : Type*} [AddCommGroup A] [Module k A] (z : A) : -z = z := by
  exact neg_eq_of_add_eq_zero_right (PencilElimination.twice (k := k) z)

variable (l m : J G t) {w' : L} (d₁ : Label G p q l w') (g : Frame (B G p q l))
  {F : End k (range (N i))} (hf : F ∈ operators (B G p q l)) (hx : Rep G p q l F x)

def matrix {V' : Type*} [AddCommGroup V'] [Module k V'] (D F : End k V') (c d : k) := D * F - F * D + c • F + d • D

include h d₀ hd hy d₁ hf hx in
theorem action : ⁅⁅y,x⁆,Z G p q i u⁆ = Z G p q (j.val+l.val+i)
    (matrix D F (G.χ l.val w * tau β f D) (G.χ j.val w' * tau (B G p q l) g F) u) := by
  have a := p.data.torus.2.1
  rw [lie_lie,hx.act,hy.act,GradedAction.positive G p h q j (odd G p.data l.property.2 a rfl) d₀ f hd hy,
    GradedAction.positive G p h q l (odd G p.data j.property.2 a rfl) d₁ g hf hx,
    G.add _ d₀.tor,G.add _ d₁.tor,d₀.zero,d₁.zero,add_zero,add_zero,add_left_comm l.val j.val,
    ← add_assoc,← map_sub,matrix,LinearMap.add_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    sub_eq_add_neg,sub_eq_add_neg,plus (k := k),plus (k := k)]
  congr 1
  abel

include h d₀ hd hy d₁ hf hx in
theorem distinct (e : m.val = j.val+l.val) : Rep G p q m
    (matrix D F (G.χ l.val w * tau β f D) (G.χ j.val w' * tau (B G p q l) g F)) ⁅y,x⁆ :=
  ⟨yy G p _ hy.inside _ hx.inside,e.symm ▸ G.close _ _ _ hy.wt _ hx.wt,
    fun z => by rw [e]; exact action G p h q j z d₀ f hd hy l d₁ g hf hx⟩

variable (hF : F ∈ operators (B G p q j)) (hz : Rep G p q j F x)

include h d₀ f hd hy hF hz in
theorem central (l : J G t) : ⁅high G p q l,⁅y,x⁆⁆ = 0 := by
  by_cases n : l.val = j.val
  · obtain rfl : l = j := Subtype.ext n
    rw [leibniz_lie,(GradedForm.testY G p q l hy.wt).mp hy.inside,
      (GradedForm.testY G p q l hz.wt).mp hz.inside,zero_lie,lie_zero,add_zero]
  let m : J G t := ⟨l.val+j.val,(line (show Pair l.val j.val from ⟨l.property.1,j.property.1,n⟩) rfl).1.2.1,
    by rw [G.add _ p.data.torus.1,l.property.2,j.property.2,zero_add]⟩
  have t : l.val = m.val+j.val := by change l.val = l.val+j.val+j.val; rw [add_assoc,PencilSwitch.cancel,add_zero]
  have r := edge G p h q j d₀ f hd hy
  have s := edge G p h q j d₀ f hF hz
  rw [leibniz_lie,r l m rfl,s l m rfl,smul_lie,lie_smul,← lie_skew y (high G p q m),plus (k := k),
    s m l t,r m l t,smul_smul,smul_smul,show G.χ m.val w * tau β f D * (G.χ l.val w * tau β f F) =
      G.χ m.val w * tau β f F * (G.χ l.val w * tau β f D) by ring,PencilElimination.twice (k := k)]

include h d₀ hd hy hF hz in
theorem same : ∃ c : k, ⁅y,x⁆ = c • t ∧ matrix D F (tau β f D) (tau β f F) = c • (1 : End k E) := by
  have a := p.data.torus.2.1
  have b := p.data.torus.1
  have z := PencilSwitch.same G hy.wt hz.wt
  let c := G.χ i ⁅y,x⁆
  refine ⟨c,sub_eq_zero.mp (separate G p a (Submodule.sub_mem _ z (Submodule.smul_mem _ c b)) ?_ ?_),?_⟩
  · rw [map_sub,map_smul,a,smul_eq_mul,mul_one]; exact sub_self _
  · intro l
    have g := central G p h q j d₀ f hd hy hF hz l
    rw [← lie_skew,plus (k := k),G.act _ z _ _ (GradedAlt.member G p q l).2] at g
    rw [map_sub,map_smul,l.property.2,smul_zero,sub_zero]
    exact (smul_eq_zero.mp g).resolve_right (nz G p h q l)
  apply LinearMap.ext
  intro v
  have e := action G p h q j v d₀ f hd hy j d₀ f hF hz
  rw [PencilSwitch.cancel,zero_add,d₀.unit,one_mul,one_mul,G.act _ z _ _ (OddAtlas.wt G p q a v),← map_smul] at e
  exact OddAtlas.inj G p q i e.symm

end LieCharTwo.GradedEven
