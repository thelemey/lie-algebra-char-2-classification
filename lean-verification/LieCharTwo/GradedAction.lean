import LieCharTwo.GradedRep

namespace LieCharTwo.GradedAction

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix GradedRep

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

include h ha d₀ hd hy in
theorem shift (l : J G t) : ⁅⁅y,high G p q l⁆,V G p q a u⁆ =
    Z G p q (j.val+(l.val+a)) ((G.χ (l.val+j.val) w * tau β f D) • u) := by
  rw [← lie_skew y (high G p q l),← neg_one_smul k,PencilTable.minus,one_smul]
  by_cases n : l.val = j.val
  · have e := (GradedForm.testY G p q j hy.wt).mp hy.inside
    obtain rfl : l = j := Subtype.ext n
    rw [e,zero_lie,G.add _ d₀.tor,PencilElimination.twice (k := k),zero_mul,zero_smul,map_zero]
  let m : J G t := ⟨l.val+j.val,(line (show Pair l.val j.val from ⟨l.property.1,j.property.1,n⟩) rfl).1.2.1,
    by rw [G.add _ p.data.torus.1,l.property.2,j.property.2,zero_add]⟩
  rw [edge G p h q j d₀ f hd hy l m rfl,smul_lie,up G p q m ha,map_smul,← add_assoc,add_comm j.val]

def Pos (w : L) (f : Frame β) (D : End k E) (y : L) (a : I) := ∀ u : E,
  ⁅y,Z G p q a u⁆ = Z G p q (j.val+a) (D u + (G.χ a w * tau β f D) • u)

def Neg (w : L) (f : Frame β) (D : End k E) (y : L) (a : I) := ∀ u : E,
  ⁅y,V G p q a u⁆ - V G p q (j.val+a) (D u + (G.χ (j.val+a) w * tau β f D) • u) ∈ M₁

include h ha d₀ hd hy in
theorem step (l : J G t) : Pos G p q j w f D y (l.val+a) ↔ Neg G p q j w f D y a := by
  let c := G.χ (l.val+j.val) w * tau β f D
  have g := odd G p.data j.property.2 ha rfl
  have z (u : E) : ⁅high G p q l,⁅y,V G p q a u⁆⁆ = ⁅y,Z G p q (l.val+a) u⁆ - Z G p q (j.val+(l.val+a)) (c • u) := by
    rw [← up G p q l ha,leibniz_lie y,GradedAction.shift G p h q j ha u d₀ f hd hy,add_sub_cancel_left]
  have t (u v : E) : ⁅y,V G p q a u⁆ - V G p q (j.val+a) v ∈ M₁ ↔ ⁅y,Z G p q (l.val+a) u⁆ = Z G p q (j.val+(l.val+a)) (v + c • u) := by
    have g₁ : V G p q a u ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q ha u),ha])
    have g₂ : V G p q (j.val+a) v ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ (vwt G p q g v),g])
    rw [← test G p h q l (Submodule.sub_mem _ (so _ ((OddLayers.sub G p).2.1 hy.inside) _ g₁) g₂),
      lie_sub,z,up G p q l g,add_left_comm l.val j.val,sub_eq_zero,sub_eq_iff_eq_add,map_add]
  have e : G.χ (j.val+a) w + G.χ (l.val+j.val) w = G.χ (l.val+a) w := by
    rw [← G.add _ d₀.tor,add_comm,add_assoc,← add_assoc j.val,PencilSwitch.cancel,zero_add]
  apply forall_congr'
  intro u
  rw [t,add_assoc,← add_smul,show G.χ (j.val+a) w * tau β f D + c = G.χ (l.val+a) w * tau β f D by
    unfold c; rw [← add_mul,e]]

include h ha d₀ hd hy in
theorem positive : Pos G p q j w f D y a := by
  obtain ⟨l,m,e⟩ := path G p ha
  have g := odd G p.data m.property.2 p.data.torus.2.1 rfl
  have t := step G p h q j g d₀ f hd hy m
  rw [← add_assoc,PencilSwitch.cancel,zero_add] at t
  rw [← e]
  apply (step G p h q j g d₀ f hd hy l).mpr
  apply t.mp
  intro u
  rw [d₀.zero,zero_mul,zero_smul,add_zero,hy.act]

include h ha d₀ hd hy in
theorem negative : Neg G p q j w f D y a :=
  (step G p h q j ha d₀ f hd hy j).mp
    (GradedAction.positive G p h q j (odd G p.data j.property.2 ha rfl) d₀ f hd hy)

include h ha d₀ in
theorem mixed : Rep G p q j (phi β u v + (G.χ a w * β u v) • (1 : End k E)) (cross G p q j a u v) := by
  let A := phi β u v + (G.χ a w * β u v) • (1 : End k E)
  have t := alternating G p h q j
  have d : A ∈ operators β := Submodule.add_mem _ (wedge β u v) (Submodule.smul_mem _ _
    (show (1 : End k E) ∈ operators β from fun x => t x))
  obtain ⟨f⟩ := SymplecticFour.make β (GradedForm.nondeg G p h q j) t (GradedForm.sym G p q j) p.rank
  obtain ⟨x,hx,_⟩ := realize G p h q j d₀ f d
  have g : tau β f A = β u v := by
    unfold A
    rw [map_add,SymplecticFour.trace β t (GradedForm.sym G p q j) p.rank f,map_smul,
      SymplecticFour.scalar,smul_zero,add_zero]
  have l := GradedWedge.inside G p q j ha u v
  have m := GradedWedge.weight G p q j ha u v
  have e : cross G p q j a u v - x ∈ U₂ := by
    apply GradedAlt.faithful G p h q j ha (Submodule.sub_mem _ l hx.inside) (Submodule.sub_mem _ m hx.wt)
    intro z
    rw [sub_lie,GradedWedge.action G p q j ha,positive G p h q j ha d₀ f d hx z,g]
    unfold A
    rw [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,SymplecticFour.apply,add_assoc,PencilElimination.twice (k := k),add_zero,sub_self]
  refine ⟨l,m,fun z => ?_⟩
  have s := um G p _ e _ (OddAtlas.mem G p q i z)
  exact (sub_eq_zero.mp (by rw [← sub_lie]; exact s : ⁅cross G p q j a u v,Z G p q i z⁆ - ⁅x,Z G p q i z⁆ = 0)).trans (hx.act z)

end LieCharTwo.GradedAction
