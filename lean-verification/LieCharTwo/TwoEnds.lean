import LieCharTwo.TwoNormal
import LieCharTwo.TwoExtreme

namespace LieCharTwo.TwoEnds

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords SymplecticSix GradedRep GradedTable TwoRows TwoNormal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a : I} {t : L}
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


local notation "A" => (LieAlgebra.ad k L : C2 k L)
local notation "s₁" => high G p q
local notation "x₁" => low G p q
local notation "Z₁" => Z G p q
local notation "V₁" => V G p q

variable {C : C2 k L} (c : TwoCycle.Closed (laws G p) (W 0) C)
  (l m : J G t) {w : L} {f : SymplecticFour.Frame (B G p q j)}
  (T : Table G p q j f w)

local notation "β" => B G p q j
local notation "τ" => SymplecticFour.tau β f
local notation "π₁" => coord G p q



variable {s : J G t → I → k} (b : Scalar G p q j C s)
  {D : End k E} (hd : D ∈ operators β) (hy : Rep G p q l D y) (td : τ D = 1)
  (n : J G t) (e : n.val = m.val+l.val)


include p in
theorem disjoint (hx : x ∈ W 0) (u : x ∈ U₂) : x = 0 := by
  have g : proj p.internal 0 x ∈ k ∙ r 0 := (WeightBlocks.member p.internal u 0).1
  obtain ⟨z,e⟩ := Submodule.mem_span_singleton.mp g
  rw [← WeightBlocks.self p.internal hx,← e,p.zero,smul_zero,Submodule.coe_zero]

include c in
theorem toral : C (x₁ m) (s₁ m) = 0 :=
  disjoint G p (by
    have e := FirstWeight.bilinear G p c.rel (low_wt G p q m) (high_wt G p q m)
    rwa [PencilSwitch.cancel] at e) (TwoExtreme.top _ c _ (high_mem G p q m))

include c in
theorem odd (hx : x ∈ W m.val) (hy : y ∈ O) : C x y ∈ O := by
  have v : ⁅t,C x y⁆ = C ⁅t,x⁆ y + C x ⁅t,y⁆ := (c.rel.2 t p.data.torus.1).2 x y
  apply SpecialSizes.mem.mpr
  rw [v,G.act _ p.data.torus.1 _ _ hx,m.property.2,zero_smul,map_zero,LinearMap.zero_apply,zero_add,
    OddMoves.act hy,one_smul]

include h ha c in
theorem exchange (u : E) :
    C (x₁ m) (Z₁ (m.val+a) u) = Z₁ a (mat G p q m C a u) := by
  have y := oddV G p q ha u
  have z := high_mem G p q m
  have r : ⁅x₁ m,s₁ m⁆ ∈ W 0 := by rw [TwoCycle.lie (k := k),OddShifts.dual G p h]; exact p.data.torus.1
  have g := TwoExtreme.opposite _ c (low_mem G p q m) z y r (toral G p q c m)
    (odd G p c m (low_wt G p q m) ((laws G p).mo ((laws G p).uo _ z _ y)))
    (odd G p c m (low_wt G p q m) y)
  have f : ⁅s₁ m,C (x₁ m) (V₁ a u) - V₁ (m.val+a) (mat G p q m C a u)⁆ = 0 :=
    (laws G p).um _ z _ (residue G p h q m ha C c.rel u)
  rw [lie_sub,sub_eq_zero,up G p q m (OddNeighbors.odd G p.data m.property.2 ha rfl),
    ← add_assoc,PencilSwitch.cancel,zero_add] at f
  rw [up G p q m ha,f] at g
  exact g

include h ha c b in
theorem exchange_scalar (u : E) :
    C (x₁ m) (Z₁ a u) = Z₁ (m.val+a) (s m (m.val+a) • u) := by
  have hm := OddNeighbors.odd G p.data m.property.2 ha rfl
  have z := exchange G p h q hm c m u
  rwa [← add_assoc,PencilSwitch.cancel,zero_add,b.eqn _ _ hm,LinearMap.smul_apply,one_apply_eq_self] at z

include h ha in
theorem lower (u : E) {r : k} (g : x - r • x₁ n ∈ Y₀) :
    π₁ (n.val+a) ⁅x,Z₁ a u⁆ = r • u := by
  have d := (laws G p).ym _ g _ (OddAtlas.mem G p q a u)
  have f := TwoCoords.kill G p q (n.val+a) _ (Submodule.mem_sup_right d)
  rwa [sub_lie,smul_lie,map_sub,map_smul,TwoCoords.read G p q
    (OddNeighbors.odd G p.data n.property.2 ha rfl) (down G p h q n ha u),sub_eq_zero] at f

include h c b e in
theorem coefficient :
    C (x₁ m) (x₁ l) - (s m (n.val+i)+s l (n.val+i)) • x₁ n ∈ Y₀ := by
  have g := FirstWeight.bilinear G p c.rel (low_wt G p q m) (low_wt G p q l)
  rw [← e] at g
  obtain ⟨r,z⟩ := GradedPair.axis G p q n g
  have t : C (x₁ m) (x₁ l) - r • x₁ n ∈ Y₀ := by
    apply (GradedForm.testY G p q n ((W n.val).sub_mem g ((W n.val).smul_mem _ (low_wt G p q n)))).mpr
    rw [lie_sub,lie_smul,z,OddShifts.dual G p h,sub_self]
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide : 0 < finrank k E)
  obtain ⟨u,nu⟩ := exists_ne (0 : E)
  have hi := p.data.torus.2.1
  have ha := OddNeighbors.odd G p.data l.property.2 hi rfl
  have hl := OddNeighbors.odd G p.data l.property.2 ha rfl
  have hm := OddNeighbors.odd G p.data m.property.2 ha rfl
  have d := TwoExtreme.lows _ c _ (TwoCoords.kill G p q (n.val+(l.val+i))) (x₁ m) (x₁ l)
    (OddAtlas.mem G p q (l.val+i) u) (down G p h q l ha u) (down G p h q m ha u)
  have r₁ : n.val+(l.val+i) = m.val+(l.val+(l.val+i)) := by rw [e,add_assoc]
  have r₂ : n.val+(l.val+i) = l.val+(m.val+(l.val+i)) := by rw [e,add_assoc,add_left_comm m.val]
  rw [lower G p h q ha n u t,exchange_scalar G p h q j ha c l b,exchange_scalar G p h q j ha c m b,
    r₁,TwoCoords.read G p q (OddNeighbors.odd G p.data m.property.2 hl rfl) (down G p h q m hl _),
    ← TwoCoords.eval G p q m C,← r₁,r₂,
    TwoCoords.read G p q (OddNeighbors.odd G p.data l.property.2 hm rfl) (down G p h q l hm _),
    ← TwoCoords.eval G p q l C,b.eqn _ _ hl,b.eqn _ _ hm,
    LinearMap.smul_apply,LinearMap.smul_apply,one_apply_eq_self,
    ← add_assoc l.val l.val,PencilSwitch.cancel,zero_add,b.base,b.base,zero_smul,add_zero,zero_add,
    ← add_assoc m.val l.val,← e,add_assoc,← add_smul,← add_smul] at d
  have w := (smul_eq_zero.mp d).resolve_right nu
  have a : r = s m (n.val+i) + s l (n.val+i) :=
    (eq_neg_iff_add_eq_zero.mpr w).trans (neg_eq_of_add_eq_zero_right (Transvections.twice (k := k) _))
  rwa [a] at t

end LieCharTwo.TwoEnds
