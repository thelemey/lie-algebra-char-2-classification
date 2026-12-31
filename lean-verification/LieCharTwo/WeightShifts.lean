import LieCharTwo.WeightAtlas

namespace LieCharTwo.WeightShifts

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a : Index n} {r : Index n → k} {t x y : L} (h : Special T i r t)
  (u : J r) (ha : r a = 1)

open EvenShift EvenMoves

open scoped Classical

open WeightReturn WeightPaths

variable (b : Dual T i r t) (w : J r) (c : J r → k) (m : Normal h b w c)

open WeightAtlas

noncomputable def scale (g : ∀ j, c j ≠ 0) : Dual T i r t where
  s j := c j • b.s j
  x j := (c j)⁻¹ • b.x j
  high j := Submodule.smul_mem _ _ (b.high j)
  low j := Submodule.smul_mem _ _ (b.low j)
  eq j := by rw [smul_lie,lie_smul,b.eq,smul_smul,mul_inv_cancel₀ (g j),one_smul]

include h ha in
theorem test (hx : x ∈ T.X a) : ⁅b.s u,x⁆ = 0 ↔ x ∈ K T a := by
  refine ⟨fun e => ?_,fun m => kill h u ha (b.high u) m⟩
  have g := leibniz_lie (b.s u) (b.x u) x
  rw [b.eq,h.act _ _ hx,ha,one_smul,e,lie_zero,add_zero] at g
  have l := EvenShift.high h u (EvenShift.add h u ha) (b.high u) (T.bracket_mem (b.low u) hx)
  rwa [g,SectionWeights.back] at l

variable {E : Type*} [AddCommGroup E] [Module k E]

structure Atlas (T : Frame k L n) (i : Index n) (r : Index n → k) (t : L) (E : Type*)
    [AddCommGroup E] [Module k E] extends Dual T i r t where
  Z : Index n → E →ₗ[k] L
  V : Index n → E →ₗ[k] L
  dim : finrank k E = 4
  inj : ∀ a, Function.Injective (Z a)
  onto : ∀ a, r a = 1 → range (Z a) = K T a
  neg : ∀ a, r a = 1 → ∀ u, V a u ∈ T.X a
  up : ∀ j : J r, ∀ a, r a = 1 → ∀ u, ⁅s j,V a u⁆ = Z (j.val+a) u

theorem build [IsAlgClosed k] (m : Normal h b w c) : Nonempty (Atlas T i r t (W T r i)) :=
  ⟨{ toDual := scale b c m.1
     Z := Z h b w c
     V := V h b w c
     dim := WeightReturn.dim h h.axis
     inj := WeightAtlas.inj h b w c m
     onto := fun _ e => WeightAtlas.onto h e b w c m
     neg := fun _ e => negative h e b w c
     up := fun j _ e => WeightAtlas.up h j e b w c m }⟩

include h in
theorem exists_atlas [IsAlgClosed k] : Nonempty (Atlas T i r t (W T r i)) := by
  obtain ⟨b⟩ := EvenMoves.choose h
  obtain ⟨w,_,_⟩ := WeightAtlas.pair h
  obtain ⟨c,m⟩ := EvenMoves.normalize h w b
  exact build h b w c m

variable (q : Atlas T i r t E)

include ha in
theorem pos (z : E) : q.Z a z ∈ K T a := by rw [← q.onto a ha]; exact mem_range_self _ _

include h ha in
theorem down (z : E) : ⁅q.x u,q.Z a z⁆ - q.V (u.val+a) z ∈ K T (u.val+a) := by
  have e := EvenShift.add h u ha
  have y := pos ha q z
  have g := T.bracket_mem (q.low u) (GlobalThin.sub _ _ y)
  apply (test h u e q.toDual (Submodule.sub_mem _ g (q.neg _ e z))).mp
  change ⁅q.s u,⁅q.x u,q.Z a z⁆ - q.V (u.val+a) z⁆ = 0
  rw [lie_sub,q.up u _ e,SectionWeights.back,leibniz_lie,q.eq,h.act _ _ (GlobalThin.sub _ _ y),
    ha,one_smul,kill h u ha (q.high u) y,lie_zero,add_zero,sub_self]

include h ha in
theorem coordinates (hx : x ∈ T.X a) : ∃! z, x - q.V a z ∈ K T a := by
  obtain ⟨j,_,_⟩ := WeightAtlas.pair h
  have m : ⁅q.s j,x⁆ ∈ range (q.Z (j.val+a)) := by
    rw [q.onto _ (EvenShift.add h j ha)]
    exact EvenShift.high h j ha (q.high j) hx
  obtain ⟨z,e⟩ := m
  have f (v : E) : x - q.V a v ∈ K T a ↔ z = v := by
    rw [← test h j ha q.toDual (Submodule.sub_mem _ hx (q.neg _ ha v))]
    change ⁅q.s j,x - q.V a v⁆ = 0 ↔ _
    rw [lie_sub,q.up j _ ha,sub_eq_zero,← e,(q.inj _).eq_iff]
  exact ⟨z,(f z).mpr rfl,fun v hv => ((f v).mp hv).symm⟩

end LieCharTwo.WeightShifts
