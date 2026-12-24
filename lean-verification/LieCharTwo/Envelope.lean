import Mathlib

namespace LieCharTwo

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- Joint eigenvectors of an indexed family of derivations. -/
def weight {ι : Type*} (T : ι → LieDerivation k L L) (a : ι → k) : Submodule k L where
  carrier := {x | ∀ i, T i x = a i • x}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add, hx i, hy i, smul_add]
  smul_mem' := by
    intro r x hx i
    rw [map_smul, hx i, smul_comm]

variable {ι : Type*} {T : ι → LieDerivation k L L} {a b : ι → k} {x y : L}

theorem bracket_weight (hx : x ∈ weight T a) (hy : y ∈ weight T b) :
    ⁅x, y⁆ ∈ weight T (a + b) := by
  intro i
  rw [LieDerivation.apply_lie_eq_add, hx i, hy i, lie_smul, smul_lie,
    Pi.add_apply, add_smul, add_comm]

variable [CharP k 2]

theorem double_zero (K : Type*) [Field K] [CharP K 2] [LieAlgebra K L] (z : L) :
    z + z = 0 := by
  have h : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [← two_smul K, h, zero_smul]

theorem same_weight (hx : x ∈ weight T a) (hy : y ∈ weight T a) :
    ⁅x, y⁆ ∈ weight T 0 := by
  have h := bracket_weight hx hy
  have ha : a + a = 0 := by
    ext i
    change a i + a i = 0
    rw [← two_mul, show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2, zero_mul]
  rwa [ha] at h

theorem abelian_weight (h : weight T 0 = ⊥) (hx : x ∈ weight T a) (hy : y ∈ weight T a) :
    ⁅x, y⁆ = 0 := by
  have hz := same_weight hx hy
  rw [h] at hz
  exact hz

/-- Squaring a derivation by composition in characteristic two. -/
def square (D : LieDerivation k L L) : LieDerivation k L L where
  toLinearMap := D.toLinearMap.comp D.toLinearMap
  leibniz' x y := by
    change D (D ⁅x, y⁆) = ⁅x, D (D y)⁆ - ⁅y, D (D x)⁆
    rw [D.apply_lie_eq_add, map_add, D.apply_lie_eq_add, D.apply_lie_eq_add,
      sub_eq_add_neg, lie_skew, add_assoc, ← add_assoc ⁅D x, D y⁆,
      double_zero k, zero_add]


@[simp] theorem square_apply (D : LieDerivation k L L) (x : L) :
    square D x = D (D x) := rfl

theorem square_bracket (D B : LieDerivation k L L) :
    ⁅square D, B⁆ = ⁅D, ⁅D, B⁆⁆ := by
  have hn (z : L) : -z = z := neg_eq_of_add_eq_zero_left (double_zero k z)
  ext x
  simp only [LieDerivation.lie_apply, square_apply, map_add, sub_eq_add_neg, hn]
  rw [add_assoc, ← add_assoc (D (B (D x))), double_zero k, zero_add]

/-- The left adjoint action. Mathlib's inner map acts on the right. -/
def ad (K M : Type*) [Field K] [LieRing M] [LieAlgebra K M] :
    M →ₗ[K] LieDerivation K M M := -LieDerivation.inner K M M

omit [CharP k 2] in
@[simp] theorem ad_apply (x y : L) : ad k L x y = ⁅x, y⁆ := by
  change -⁅y, x⁆ = ⁅x, y⁆
  exact lie_skew _ _

omit [CharP k 2] in
theorem bracket_ad (B : LieDerivation k L L) (x : L) :
    ⁅B, ad k L x⁆ = ad k L (B x) := by
  ext y
  rw [LieDerivation.lie_apply, ad_apply, ad_apply, ad_apply,
    B.apply_lie_eq_add, add_sub_cancel_left]

theorem square_ad_centralizes (hx : x ∈ weight T a) (i : ι) :
    ⁅square (ad k L x), T i⁆ = 0 := by
  rw [square_bracket, ← lie_skew (ad k L x) (T i), bracket_ad, hx i,
    lie_neg, bracket_ad, ad_apply, lie_smul, lie_self, smul_zero, map_zero, neg_zero]

/-- Closure rules inside Der(L). No restricted structure is assumed on L. -/
inductive Generated : LieDerivation k L L → Prop where
  | base (x : L) : Generated (ad k L x)
  | add {D B} : Generated D → Generated B → Generated (D + B)
  | smul (r : k) {D} : Generated D → Generated (r • D)
  | bracket {D B} : Generated D → Generated B → Generated ⁅D, B⁆
  | sq {D} : Generated D → Generated (square D)

/-- The minimal 2-envelope as a Lie subalgebra of Der(L). -/
def envelope (K M : Type*) [Field K] [CharP K 2] [LieRing M] [LieAlgebra K M] :
    LieSubalgebra K (LieDerivation K M M) where
  carrier := {D | Generated D}
  zero_mem' := by simpa using (Generated.base (k := K) (0 : M))
  add_mem' := fun h g => Generated.add h g
  smul_mem' := fun r _ h => Generated.smul r h
  lie_mem' := fun h g => Generated.bracket h g

theorem ad_mem (x : L) : ad k L x ∈ envelope k L := Generated.base x

theorem square_mem {D : LieDerivation k L L} (h : D ∈ envelope k L) :
    square D ∈ envelope k L := Generated.sq h

theorem envelope_le {S : LieSubalgebra k (LieDerivation k L L)}
    (hi : ∀ x, ad k L x ∈ S) (hs : ∀ D ∈ S, square D ∈ S) :
    envelope k L ≤ S := by
  intro D hD
  change Generated D at hD
  induction hD with
  | base x => exact hi x
  | add _ _ u v => exact S.add_mem u v
  | smul r _ u => exact S.smul_mem r u
  | bracket _ _ u v => exact S.lie_mem u v
  | sq _ u => exact hs _ u

omit [CharP k 2] in
theorem bracket_inner (B : LieDerivation k L L) {D : LieDerivation k L L}
    (hD : D ∈ LinearMap.range (ad k L)) : ⁅B, D⁆ ∈ LinearMap.range (ad k L) := by
  obtain ⟨x, rfl⟩ := hD
  exact ⟨B x, (bracket_ad B x).symm⟩

/-- In fact the second input need not belong to the envelope. -/
theorem envelope_bracket_inner {D : LieDerivation k L L}
    (hD : D ∈ envelope k L) (B : LieDerivation k L L) :
    ⁅D, B⁆ ∈ LinearMap.range (ad k L) := by
  change Generated D at hD
  induction hD with
  | base x =>
    rw [← lie_skew, bracket_ad]
    exact Submodule.neg_mem _ ⟨B x, rfl⟩
  | add _ _ u v => rw [add_lie]; exact Submodule.add_mem _ u v
  | smul r _ u => rw [smul_lie]; exact Submodule.smul_mem _ r u
  | @bracket D F _ _ u v =>
    have he : ⁅⁅D, F⁆, B⁆ = ⁅D, ⁅F, B⁆⁆ - ⁅F, ⁅D, B⁆⁆ := by
      rw [leibniz_lie, add_sub_cancel_right]
    rw [he]
    exact Submodule.sub_mem _ (bracket_inner D v) (bracket_inner F u)
  | sq _ u => rw [square_bracket]; exact bracket_inner _ u

/-- Nonzero joint weights in the envelope come from L if the adjoint action is faithful. -/
theorem weight_lift (hinj : Function.Injective (ad k L)) (ha : a ≠ 0)
    {D : LieDerivation k L L} (hD : D ∈ envelope k L)
    (hw : ∀ i, ⁅T i, D⁆ = a i • D) :
    ∃ x ∈ weight T a, ad k L x = D := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have h : a i • D ∈ LinearMap.range (ad k L) := by
    rw [← hw i, ← lie_skew]
    exact Submodule.neg_mem _ (envelope_bracket_inner hD (T i))
  have hd : D ∈ LinearMap.range (ad k L) := by
    simpa only [inv_smul_smul₀ hi] using (LinearMap.range (ad k L)).smul_mem (a i)⁻¹ h
  obtain ⟨x, rfl⟩ := hd
  refine ⟨x, ?_, rfl⟩
  intro j
  apply hinj
  rw [← bracket_ad, hw j, map_smul]

/-- The nonzero weight spaces agree under the faithful adjoint representation. -/
theorem weight_iff (hinj : Function.Injective (ad k L)) (ha : a ≠ 0)
    (D : LieDerivation k L L) :
    (D ∈ envelope k L ∧ ∀ i, ⁅T i, D⁆ = a i • D) ↔
    ∃ x ∈ weight T a, ad k L x = D := by
  constructor
  · rintro ⟨hD, hw⟩
    exact weight_lift hinj ha hD hw
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ad_mem x, fun i => ?_⟩
    rw [bracket_ad, hx i, map_smul]

/-- If the joint zero weight in L vanishes, its centralizer in the envelope is abelian. -/
theorem centralizer_abelian (hinj : Function.Injective (ad k L)) (h : weight T 0 = ⊥)
    {D B : LieDerivation k L L} (hD : D ∈ envelope k L)
    (hd : ∀ i, ⁅T i, D⁆ = 0) (hb : ∀ i, ⁅T i, B⁆ = 0) :
    ⁅D, B⁆ = 0 := by
  obtain ⟨x, hx⟩ := envelope_bracket_inner hD B
  have hw : x ∈ weight T 0 := by
    intro i
    rw [Pi.zero_apply, zero_smul]
    apply hinj
    rw [← bracket_ad, hx, leibniz_lie, hd i, hb i, zero_lie, lie_zero, add_zero, map_zero]
  rw [h] at hw
  have he : x = 0 := hw
  rw [← hx, he, map_zero]

end LieCharTwo
