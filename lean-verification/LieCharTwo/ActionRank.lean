import Mathlib

namespace LieCharTwo.ActionRank

open Module LinearMap

variable {k L W : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup W] [Module k W] (χ : L →ₗ[k] W)

def form : L →ₗ[k] L →ₗ[k] W where
  toFun x := χ.comp (LieAlgebra.ad k L x)
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

abbrev rad := ker (form χ)

theorem mem_rad (x : L) : x ∈ rad χ ↔ ∀ y, χ ⁅x, y⁆ = 0 := by
  rw [mem_ker, LinearMap.ext_iff]
  simp [form]

theorem lie_mem {x y : L} (hx : x ∈ rad χ) (hy : y ∈ rad χ) : ⁅x, y⁆ ∈ rad χ := by
  apply (mem_rad χ _).mpr
  intro z
  rw [eq_sub_of_add_eq (leibniz_lie x y z).symm, map_sub,
    (mem_rad χ x).mp hx, (mem_rad χ y).mp hy, sub_zero]

def stabilizer : LieSubalgebra k L where
  toSubmodule := rad χ
  lie_mem' := fun hx hy => lie_mem χ hx hy

def act : rad χ →ₗ[k] Module.End k (L ⧸ rad χ) where
  toFun x := (rad χ).mapQ (rad χ) (LieAlgebra.ad k L x.val)
    (fun _ hy => lie_mem χ x.property hy)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := (rad χ).mkQ_surjective z
    change (rad χ).mkQ ⁅x.val + y.val, z⁆ = (rad χ).mkQ ⁅x.val, z⁆ + (rad χ).mkQ ⁅y.val, z⁆
    rw [add_lie, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := (rad χ).mkQ_surjective z
    change (rad χ).mkQ ⁅c • x.val, z⁆ = c • (rad χ).mkQ ⁅x.val, z⁆
    rw [smul_lie, map_smul]

theorem act_apply (x : rad χ) (y : L) :
    act χ x ((rad χ).mkQ y) = (rad χ).mkQ ⁅x.val, y⁆ := rfl

theorem mem_ker_act (x : rad χ) : x ∈ ker (act χ) ↔ ∀ y : L, ⁅x.val, y⁆ ∈ rad χ := by
  rw [mem_ker, LinearMap.ext_iff, (rad χ).mkQ_surjective.forall]
  exact forall_congr' fun _ => Submodule.Quotient.mk_eq_zero (rad χ)

variable {ι τ : Type*} (u : ι → L) (v : τ → L)

def first : L →ₗ[k] ι → W := LinearMap.pi fun i => (form χ).flip (u i)

def second : L →ₗ[k] τ → τ → W := LinearMap.pi fun i =>
  (first χ v).comp ((form (LinearMap.id : L →ₗ[k] L)).flip (v i))

theorem first_zero (h : Submodule.span k (Set.range u) ⊔ rad χ = ⊤) (x : L) :
    first χ u x = 0 ↔ x ∈ rad χ := by
  constructor
  · intro hx
    have hs : Submodule.span k (Set.range u) ⊔ rad χ ≤ ker (form χ x) := by
      refine sup_le (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact congrFun hx i
      · intro z hz
        change χ ⁅x, z⁆ = 0
        rw [← lie_skew, map_neg, (mem_rad χ z).mp hz, neg_zero]
    rw [h] at hs
    exact (mem_rad χ x).mpr fun y => hs (Submodule.mem_top : y ∈ (⊤ : Submodule k L))
  · intro hx
    exact funext fun i => (mem_rad χ x).mp hx (u i)

theorem ker_first (hu : Submodule.span k (Set.range u) = ⊤) : ker (first χ u) = rad χ := by
  ext x
  exact first_zero χ u (by rw [hu, top_sup_eq]) x

theorem second_zero (hv : Submodule.span k (Set.range v) ⊔ rad χ = ⊤) (x : rad χ) :
    second χ v x.val = 0 ↔ x ∈ ker (act χ) := by
  rw [mem_ker_act]
  constructor
  · intro hx
    have hs : Submodule.span k (Set.range v) ⊔ rad χ ≤
        (rad χ).comap (LieAlgebra.ad k L x.val) := by
      refine sup_le (Submodule.span_le.mpr ?_) (fun _ hy => lie_mem χ x.property hy)
      rintro _ ⟨i, rfl⟩
      exact (first_zero χ v hv ⁅x.val, v i⁆).mp (congrFun hx i)
    rw [hv] at hs
    exact fun y => hs (Submodule.mem_top : y ∈ (⊤ : Submodule k L))
  · intro hx
    exact funext fun i => (first_zero χ v hv _).mpr (hx (v i))

abbrev stack := (first χ u).prod (second χ v)

theorem mem_stack (hu : Submodule.span k (Set.range u) = ⊤) (x : L) :
    x ∈ ker (stack χ u v) ↔ x ∈ rad χ ∧ second χ v x = 0 := by
  rw [← ker_first χ u hu]
  rw [mem_ker, mem_ker]
  change (first χ u x, second χ v x) = (0, 0) ↔ _
  rw [Prod.mk.injEq]

def kernelEquiv (hu : Submodule.span k (Set.range u) = ⊤)
    (hv : Submodule.span k (Set.range v) ⊔ rad χ = ⊤) :
    ker (act χ) ≃ₗ[k] ker (stack χ u v) where
  toFun x := ⟨x.val.val, (mem_stack χ u v hu _).mpr
    ⟨x.val.property, (second_zero χ v hv x.val).mpr x.property⟩⟩
  invFun x := ⟨⟨x.val, ((mem_stack χ u v hu _).mp x.property).1⟩,
    (second_zero χ v hv _).mp ((mem_stack χ u v hu _).mp x.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def actionRank := finrank k (range (act χ))

theorem rank_stack [FiniteDimensional k L] (hu : Submodule.span k (Set.range u) = ⊤)
    (hv : Submodule.span k (Set.range v) ⊔ rad χ = ⊤) :
    finrank k (range (stack χ u v)) = finrank k (range (first χ u)) + actionRank χ := by
  have h := finrank_range_add_finrank_ker (first χ u)
  rw [ker_first χ u hu] at h
  have h₁ := finrank_range_add_finrank_ker (stack χ u v)
  have h₂ := finrank_range_add_finrank_ker (act χ)
  have h₃ := (kernelEquiv χ u v hu hv).finrank_eq
  unfold actionRank
  omega

theorem act_lie (x y : rad χ) (z : L ⧸ rad χ) :
    act χ x (act χ y z) = act χ ⟨⁅x.val, y.val⁆, lie_mem χ x.property y.property⟩ z +
      act χ y (act χ x z) := by
  obtain ⟨z, rfl⟩ := (rad χ).mkQ_surjective z
  simp only [act_apply]
  rw [leibniz_lie, map_add]

end LieCharTwo.ActionRank
