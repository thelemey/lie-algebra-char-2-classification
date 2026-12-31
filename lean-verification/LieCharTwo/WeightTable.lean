import LieCharTwo.WeightTorus
import LieCharTwo.WeightEdges

namespace LieCharTwo.WeightTable

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)
open WeightPair
open WeightOuter WeightWedge SymplecticFour SymplecticSix

variable {w : L} (d : WeightLabel.Label q j w) (f : SymplecticFour.Frame (B q j))
  (l : J r) {D F : End k E}

local notation "β" => B q j
local notation "τ" => SymplecticFour.tau β f
open WeightRep

variable (hd : D ∈ operators (B q j)) (hy : Rep q l D y)

open GradedEven

noncomputable def restriction (q : Chart T i r t E) :
    T.H →ₗ[k] ({a // r a = 0} → k) :=
  LinearMap.pi (fun a => (q.χ (i+a.val)).comp T.H.subtype)

theorem rank : finrank k (range (restriction q)) = 3 := by
  have g : Function.Injective (restriction q) := by
    intro x y e
    have m (a) (z : r a = 0) : q.χ (i+a) ((x : L)-y) = 0 := by
      rw [map_sub,sub_eq_zero]; exact congrFun e ⟨a,z⟩
    have u := m _ (GlobalCount.zero q.h)
    rw [add_zero] at u
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply WeightLabel.separate q q.h.axis (T.H.sub_mem x.property y.property) u
    intro j
    have v := m _ j.property.2
    rwa [q.sum,u,zero_add] at v
  rw [LinearMap.finrank_range_of_inj g,q.h.dim]

structure Table (w : L) : Prop where
  label : WeightLabel.Label q j w
  injective : Set.InjOn (fun a => q.χ a w) {a | r a = 0}
  inner : finrank k (range (restriction q)) = 3 ∧
    (fun _ : {a // r a = 0} => (1 : k)) ∈ range (restriction q) ∧ (fun a : {z // r z = 0} => q.χ a.val w) ∈ range (restriction q)
  full : ∀ g : Index n → k, WeightTorus.Affine r g ↔
    ∃ D ∈ Submodule.span k (Set.range T.op), ∀ a, r a = 0 → ∀ x ∈ T.X (i+a), D x = g a • x
  nd : (β).Nondegenerate
  alt : (β).IsAlt
  dim : finrank k (operators β) = 6
  onto : ∀ l, ∀ D ∈ operators β, ∃ y, Rep q l D y
  unique : ∀ l : J r, ∀ y ∈ GlobalStab.plane T i l.val, ∃! D : End k E, D ∈ operators β ∧ Rep q l D y
  diag : ∀ a, r a = 1 → ∀ u v, ⁅q.V a u,q.Z a v⁆ = β u v • (w + q.χ a w • t)
  pairs : ∀ a, r a = 1 → ∀ l : J r, ∀ u v,
    ⁅q.Z (l.val+a) u,q.Z a v⁆ = (q.χ l.val w * β u v) • q.s l ∧
    ⁅q.V a u,q.V (l.val+a) v⁆ - (q.χ l.val w * β u v) • q.x l ∈ GlobalStab.plane T i l.val ∧
    Rep q l (q.χ l.val w • phi β u v + (q.χ a w * β u v) • (1 : End k E)) ⁅q.V a u,q.Z (l.val+a) v⁆
  odd : ∀ l : J r, ∀ D ∈ operators β, ∀ y, Rep q l D y → ∀ a, r a = 1 →
    WeightAction.Pos q j w f l D y a ∧ WeightAction.Neg q j w f l D y a
  outer : ∀ l m n : J r, n.val = m.val+l.val → Rep q n 1 ⁅q.s m,q.x l⁆ ∧
    ∀ D ∈ operators β, ∀ y, Rep q l D y → ⁅q.s m,y⁆ = (q.χ n.val w / q.χ l.val w * τ D) • q.s n ∧
      ⁅y,q.x m⁆ - (q.χ n.val w / q.χ l.val w * τ D) • q.x n ∈ GlobalStab.plane T i n.val
  equal : ∀ l : J r, ∀ D ∈ operators β, ∀ y, Rep q l D y → ⁅q.s l,y⁆ = 0 ∧ ⁅y,q.x l⁆ ∈ T.H ∧
    ∀ F ∈ operators β, ∀ x, Rep q l F x → ∃ c : k, ⁅y,x⁆ = c • t ∧ matrix D F (τ D) (τ F) = c • (1 : End k E)
  bracket : ∀ l m n : J r, n.val = l.val+m.val → ∀ D ∈ operators β, ∀ y, Rep q l D y →
    ∀ F ∈ operators β, ∀ x, Rep q m F x → Rep q n (matrix D F (q.χ m.val w / q.χ l.val w * τ D)
      (q.χ l.val w / q.χ m.val w * τ F)) ⁅y,x⁆

include d in
theorem table : Table q j f w := by
  refine ⟨d,WeightLabel.injective q j d,⟨rank q,⟨⟨t,q.h.tor⟩,?_⟩,⟨⟨w,d.tor⟩,?_⟩⟩,
    WeightTorus.iff_affine q.h,nondeg q j,alternating q j,SymplecticSix.size β (nondeg q j) q.dim,?_,
    fun l _ e => WeightRep.complete q j l e,fun _ e u v => WeightLabel.diagonal q j e u v d,?_,
    fun l _ a _ b _ g => ⟨WeightAction.positive q j g d f l a b,WeightAction.negative q j g d f l a b⟩,
    fun l m n e => ⟨WeightEdges.identity q l m n e,fun _ a _ b =>
      ⟨WeightRep.edge q j d f l a b m n e,WeightEdges.lower q j d f l a b m n e⟩⟩,
    fun l _ a _ b => ⟨(WeightOuter.test q l b.inside.1).mp b.inside,T.same_mem_H b.inside.1 (q.low l),
      fun _ c _ e => WeightEven.same q j d f l a b c e⟩,
    fun l m n e _ a _ b _ c _ g => WeightEven.distinct q j d f l a b m n c g e⟩
  · funext a
    change q.χ (i+a.val) t = 1
    rw [bit,q.h.add,q.h.axis,a.property,add_zero]
  · funext a
    change q.χ (i+a.val) w = _
    rw [q.sum,d.zero,zero_add]
  · intro l D hd
    obtain ⟨y,a,_⟩ := realize q j d f l hd
    exact ⟨y,a⟩
  intro a ha l u v
  exact ⟨by rw [WeightOuter.positive q l ha,d.scale l],by rw [← d.scale l]; exact WeightOuter.negative q l ha u v,
    WeightEdges.mixed q j ha u v d l⟩

theorem exists_table : ∃ f : SymplecticFour.Frame β, ∃ w, Table q j f w := by
  obtain ⟨w,d⟩ := WeightLabel.label q j
  obtain ⟨f⟩ := SymplecticFour.make β (nondeg q j) (alternating q j) (sym q j) q.dim
  exact ⟨f,w,table q j d f⟩

end LieCharTwo.WeightTable
