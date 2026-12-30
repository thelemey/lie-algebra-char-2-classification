import LieCharTwo.TwoRows
import LieCharTwo.TwoBlocks

namespace LieCharTwo.TwoChange

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift GradedLabels FirstClass FirstWeight TwoCoords SymplecticSix GradedRep GradedTable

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

include h in
theorem assemble (y : J G t → L) (yw : ∀ l, y l ∈ W l.val) (ym : ∀ l, y l ∈ Y₀)
    (R : I → End k E) :
    ∃ g ∈ unary (W 0) A, one (flag (laws G p)) 2 g ∧
      (∀ l, g (x₁ l) = y l) ∧ (∀ a, G.χ a t = 1 → ∀ u, g (V₁ a u) = Z₁ a (R a u)) := by
  let D : J G t → End k L := fun l => ((G.χ i).comp (A (s₁ l))).smulRight (y l)
  let F : I → End k L := fun a => (Z₁ a).comp ((R a).comp (π₁ a))
  have evalD (l : J G t) (x : L) : D l x = G.χ i ⁅s₁ l,x⁆ • y l := rfl
  have z (l : J G t) (x : L) (hx : x ∈ W l.val) (m : x ∈ Y₀) : D l x = 0 := by
    rw [evalD,(GradedForm.testY G p q l hx).mp m,map_zero,zero_smul]
  have v (a : I) (x : L) : F a x = Z₁ a (R a (π₁ a x)) := rfl
  have r (a : I) (b : G.χ a t = 1) (x : L) (_ : x ∈ W a) (m : x ∈ M₁) : F a x = 0 := by
    rw [v,TwoCoords.kill G p q a x (Submodule.mem_sup_right m),map_zero,map_zero]
  obtain ⟨g,b,u,e,d⟩ := TwoBlocks.assemble G p D F
    (fun l x _ => (W l.val).smul_mem (G.χ i ⁅s₁ l,x⁆) (yw l)) (fun l x _ => (Y₀).smul_mem (G.χ i ⁅s₁ l,x⁆) (ym l))
    (fun l x hx m => by rw [z l x hx m]; exact Submodule.zero_mem _)
    (fun l x hx m => z l x hx ((laws G p).uy m))
    (fun a h x _ => OddAtlas.wt G p q h (R a (π₁ a x))) (fun a _ x _ => OddAtlas.mem G p q a (R a (π₁ a x))) r
  refine ⟨g,b,u,fun l => ?_,fun a ha u => ?_⟩
  · rw [e l _ (low_wt G p q l),evalD,OddShifts.dual G p h,p.data.torus.2.1,one_smul]
  rw [d _ ha _ (vwt G p q ha u),v,TwoCoords.left G p q ha]

include h ha T in
theorem boundary {D R : End k E} {g : End k L} (hg : g ∈ unary (W 0) A)
    (o : one (flag (laws G p)) 2 g) (hd : D ∈ operators β) (hy : Rep G p q m D (g (x₁ m)))
    (e : ∀ u, g (V₁ a u) = Z₁ a (R u)) :
    mat G p q m (d1 A g) a = D + (G.χ (m.val+a) w / G.χ m.val w * τ D) • (1 : End k E) + R := by
  apply LinearMap.ext
  intro u
  have b := OddNeighbors.odd G p.data m.property.2 ha rfl
  have v := G.close _ _ _ (low_wt G p q m) _ (vwt G p q ha u)
  have z := TwoCoords.kill G p q (m.val+a) _ (Submodule.mem_sup_right (odd_image G p hg o v b))
  change π₁ (m.val+a) (⁅g (x₁ m),V₁ a u⁆ + ⁅x₁ m,g (V₁ a u)⁆ - g ⁅x₁ m,V₁ a u⁆) =
    D u + (G.χ (m.val+a) w / G.χ m.val w * τ D) • u + R u
  rw [map_sub,z,sub_zero,map_add,e,TwoCoords.read G p q b (T.odd m D hd _ hy _ ha u).2,
    TwoCoords.read G p q b (down G p h q m ha (R u))]

include h T in
theorem realize (D : J G t → End k E) (hd : ∀ m, D m ∈ operators β) (R : I → End k E) :
    ∃ g ∈ unary (W 0) A, one (flag (laws G p)) 2 g ∧ ∀ m : J G t, ∀ a, G.χ a t = 1 →
      mat G p q m (d1 A g) a =
        D m + (G.χ (m.val+a) w / G.χ m.val w * τ (D m)) • (1 : End k E) + R a := by
  choose y r using fun m => T.onto m (D m) (hd m)
  obtain ⟨g,b,u,e,d⟩ := assemble G p h q y (fun m => (r m).wt) (fun m => (r m).inside) R
  refine ⟨g,b,u,fun m a ha => boundary G p h q j ha m T b u (hd m) ?_ (d _ ha)⟩
  rw [e]; exact r m

theorem add (C D : C2 k L) (a : I) :
    mat G p q j (C+D) a = mat G p q j C a + mat G p q j D a := by
  apply LinearMap.ext
  intro u
  simp only [TwoCoords.eval,LinearMap.add_apply,map_add]

end LieCharTwo.TwoChange
