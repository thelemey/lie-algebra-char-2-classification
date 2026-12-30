import LieCharTwo.TwoRows
import LieCharTwo.MatrixGrid

namespace LieCharTwo.TwoGrid

set_option maxHeartbeats 1000000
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
local notation "Λ" => {a : I // G.χ a t = 1}

variable (n : J G t) (e : n.val = m.val+l.val)

include h ha c T e in
theorem tests :
    MatrixTransport.Edge β (mat G p q m C a + mat G p q l C a)
      (mat G p q m C (l.val+a) + mat G p q l C (l.val+a)) ∧
    ∀ u, MatrixRows.weighted β (mat G p q m C a) (mat G p q l C a) (mat G p q n C a)
      (G.χ m.val w) (G.χ l.val w) u = 0 := by
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide : 0 < finrank k E)
  have g := TwoRows.equation G p h q j ha c l m T (D := 1) (fun u => T.alt u) n e
  rw [SymplecticFour.scalar] at g
  have t (u v z : E) := TwoRows.equation G p h q j ha c l m T (wedge β v z) n e u
  simp only [SymplecticFour.trace β T.alt (GradedForm.sym G p q j) p.rank f] at t
  have d := GradedForm.dual G p h q j
  have s := GradedForm.sym G p q j
  exact ⟨MatrixTransport.edge β d s T.alt (T.label.nz l) g t,
    MatrixRows.relation β d s T.alt _ _ _ _ _ _ _ _ (T.label.nz l) g t⟩

def shift (p : Layers G i N d t r) (m : J G t) (a : Λ) : Λ :=
  ⟨m.val+a.val,OddNeighbors.odd G p.data m.property.2 a.property rfl⟩

include p e in
theorem cover (x y : Λ) : y = x ∨ y = shift G p m x ∨ y = shift G p l x ∨ y = shift G p n x := by
  have ne : m.val ≠ l.val := by
    intro g
    exact n.property.1 (by rw [e,g,PencilSwitch.cancel])
  have g : G.χ (y.val+x.val) t = 0 := by
    rw [G.add _ p.data.torus.1,y.property,x.property,PencilElimination.twice (k := k)]
  have step (z : I) (h : y.val+x.val = z) : y.val = z+x.val := by
    rw [← h,add_assoc,PencilSwitch.cancel,add_zero]
  rcases OddTransport.cover G p m l ne g with h|h|h|h
  · exact Or.inl (Subtype.ext (by simpa using step 0 h))
  · exact Or.inr (Or.inl (Subtype.ext (step _ h)))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (step _ h))))
  exact Or.inr (Or.inr (Or.inr (Subtype.ext (step n.val (h.trans e.symm)))))

include c h T e in
theorem grid : MatrixGrid.Grid β (fun a : Λ => mat G p q m C a.val)
    (fun a => mat G p q l C a.val) (fun a => mat G p q n C a.val)
    (shift G p m) (shift G p l) (shift G p n) := by
  refine ⟨fun x => ?_,fun x => (tests G p h q j x.property c l m T n e).1,fun x => ?_,fun x => ?_,
    fun x => Subtype.ext ?_,cover G p l m n e⟩
  · have g := (tests G p h q j x.property c m l T n (e.trans (add_comm _ _))).1
    rw [add_comm (mat G p q l C x.val),add_comm (mat G p q l C (m.val+x.val))] at g
    exact g
  · exact (tests G p h q j x.property c n m T l (by rw [e,← add_assoc,PencilSwitch.cancel,zero_add])).1
  · exact (tests G p h q j x.property c n l T m (by rw [e,add_left_comm,PencilSwitch.cancel,add_zero])).1
  change l.val+(m.val+x.val) = n.val+x.val
  rw [e,add_left_comm,add_assoc]

include p in
theorem remaining (ne : j.val ≠ l.val) : ∃ n : J G t, n.val = j.val+l.val := by
  refine ⟨⟨j.val+l.val,?_,?_⟩,rfl⟩
  · exact (line (show Pair j.val l.val from ⟨j.property.1,l.property.1,ne⟩) rfl).1.2.1
  rw [G.add _ p.data.torus.1,j.property.2,l.property.2,zero_add]

include c h ha T in
theorem solve (en : n.val = j.val+l.val)
    (g : ∀ u, β ((mat G p q j C a + mat G p q l C a) u) u = 0) :
    ∃ D ∈ operators β, ∃ s : I → k, s a = 0 ∧ ∀ b, G.χ b t = 1 →
      mat G p q l C b + mat G p q j C b + D = s b • (1 : End k E) := by
  exact MatrixGrid.restricted_normal β (GradedForm.dual G p h q j) (GradedForm.sym G p q j) a
    (fun b => G.χ b t = 1) (mat G p q j C) (mat G p q l C) (mat G p q n C)
    (u := shift G p j) (v := shift G p l) (w := shift G p n)
    (grid G p h q j c l j T n en) ha g

include c h ha T in
theorem polar (ne : j.val ≠ l.val) : ∃ z : k, ∀ u v,
    FirstPolar.pol (Q G p q j l w a C) u v = z * β u v := by
  obtain ⟨n,en⟩ := remaining G p j l ne
  exact MatrixGrid.restricted_line β (GradedForm.sym G p q j) a (fun b => G.χ b t = 1)
    (mat G p q j C) (mat G p q l C) (mat G p q n C)
    (u := shift G p j) (v := shift G p l) (w := shift G p n)
    (grid G p h q j c l j T n en) ha (Q G p q j l w a C)
    (TwoCoords.value G p h q j ha C c.rel l T.label)

include c h ha T in
theorem normalize (zero : Q G p q j l w a C = 0) (ne : j.val ≠ l.val) (m : J G t) :
    ∃ D ∈ operators β, ∃ s : I → k, s a = 0 ∧ ∀ b, G.χ b t = 1 →
      mat G p q m C b + mat G p q j C b + D = s b • (1 : End k E) := by
  classical
  obtain ⟨n,en⟩ := remaining G p j l ne
  have g : ∀ u, β ((mat G p q j C a + mat G p q l C a) u) u = 0 := by
    intro u
    rw [← TwoCoords.value G p h q j ha C c.rel l T.label,zero] <;> rfl
  have r : ∀ u, β ((mat G p q j C a + mat G p q n C a) u) u = 0 := by
    apply MatrixGrid.third β (P := mat G p q j C) (Q := mat G p q l C) (R := mat G p q n C) a (G.χ j.val w) (G.χ l.val w)
      (by rw [← G.add _ T.label.tor,← en]; exact T.label.nz n) g
    exact (tests G p h q j ha c l j T n en).2
  rcases OddTransport.cover G p j l ne m.property.2 with z|z|z|z
  · exact (m.property.1 z).elim
  · rw [show m = j from Subtype.ext z]
    refine ⟨0,Submodule.zero_mem _,fun _ => 0,rfl,fun x _ => ?_⟩
    rw [add_zero,zero_smul]
    exact Transvections.twice (k := k) (mat G p q j C x)
  · rw [show m = l from Subtype.ext z]
    exact solve G p h q j ha c l T n en g
  rw [show m = n from Subtype.ext (z.trans en.symm)]
  have e : l.val = j.val+n.val := by
    rw [en,← add_assoc,PencilSwitch.cancel,zero_add]
  exact solve G p h q j ha c n T l e r

end LieCharTwo.TwoGrid
