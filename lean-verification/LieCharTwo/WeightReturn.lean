import LieCharTwo.WeightSystem
import LieCharTwo.WordShift

namespace LieCharTwo.WeightReturn

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a : Index n} {r : Index n → k} {t x y : L} (h : Special T i r t)
  (u : J r) (ha : r a = 1)

open EvenShift EvenMoves

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module k V] (d : WeightSystem.System T i u.val t V)

noncomputable def W (T : Frame k L n) (r : Index n → k) (a : Index n) : Submodule k (M T r) :=
  if r a = 1 then (K T a).comap (M T r).subtype else ⊥

include ha in
theorem mem (z : M T r) : z ∈ W T r a ↔ (z : L) ∈ K T a := by
  rw [W,if_pos ha]; rfl

include h ha in
theorem dim : finrank k (W T r a) = 4 := by
  have g : (W T r a).map (M T r).subtype = K T a := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y,e,rfl⟩; exact (mem ha y).mp e
    intro m
    exact ⟨⟨x,EvenShift.sub T ha m⟩,(mem ha _).mpr m,rfl⟩
  rw [((W T r a).equivMapOfInjective _ (M T r).subtype_injective).finrank_eq,g]
  exact (GlobalDimensions.odd h a ha).2

noncomputable def A (b : x ∈ K T u.val) : End k (M T r) :=
  (LieAlgebra.ad k L x : End k L).restrict (fun _ m => preserve h u b m)

noncomputable def F (v : V) : End k (M T r) := A h u d.inside * A h u (d.mem v)

theorem stay (v : V) (z : M T r) (m : z ∈ W T r i) : F h u d v z ∈ W T r i := by
  have a := stable h u h.axis (d.mem v) ((mem h.axis _).mp m)
  have f := stable h u (EvenShift.add h u h.axis) d.inside a
  rw [SectionWeights.back] at f
  exact (mem h.axis _).mpr f

noncomputable def P : V →ₗ[k] End k (W T r i) where
  toFun v := (F h u d v).restrict (stay h u d v)
  map_add' v w := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change ⁅d.root,⁅d.w (v+w),(z.val : L)⁆⁆ =
      ⁅d.root,⁅d.w v,(z.val : L)⁆⁆ + ⁅d.root,⁅d.w w,(z.val : L)⁆⁆
    rw [map_add,add_lie,lie_add]
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change ⁅d.root,⁅d.w (c • v),(z.val : L)⁆⁆ = c • ⁅d.root,⁅d.w v,(z.val : L)⁆⁆
    rw [map_smul,smul_lie,lie_smul]

theorem formula (v : V) (z : W T r i) : ((P h u d v z).val : L) = ⁅d.root,⁅d.w v,(z.val : L)⁆⁆ := rfl

theorem twice (v w : V) (z : W T r i) :
    ((P h u d v (P h u d w z)).val : L) = ⁅d.w v,⁅d.w w,(z.val : L)⁆⁆ := by
  have s (v : V) (x : L) : ⁅d.root,⁅d.w v,x⁆⁆ = ⁅d.w v,⁅d.root,x⁆⁆ := by
    rw [leibniz_lie,d.central,zero_lie,zero_add]
  have g := d.square _ (GlobalThin.sub _ _ ((mem h.axis z.val).mp z.property))
  rw [formula,formula,s,s w,s w,g]

theorem weyl (v w : V) (z : W T r i) : P h u d v (P h u d w z) =
    P h u d w (P h u d v z) + d.B v w • z := by
  apply Subtype.ext
  apply Subtype.ext
  change ((P h u d v (P h u d w z)).val : L) = ((P h u d w (P h u d v z)).val : L) + d.B v w • (z.val : L)
  rw [twice,twice,leibniz_lie,d.bracket,smul_lie,EvenShift.act h z.val.property,add_comm]

theorem rigid [IsAlgClosed k] [FiniteDimensional k V] : SpinScalar.TrivialComm (P h u d) :=
  SpinScalar.trivial_of_minimal d.B (P h u d) 2 d.alt d.nd d.dim (dim h h.axis) (weyl h u d)

end LieCharTwo.WeightReturn
