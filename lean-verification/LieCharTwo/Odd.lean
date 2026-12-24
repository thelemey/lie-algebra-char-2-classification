import LieCharTwo.Weights

namespace LieCharTwo

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- Linear span of brackets, not just the set of values. -/
def brackets (W : Submodule k L) : Submodule k L :=
  Submodule.span k {z | ∃ x ∈ W, ∃ y ∈ W, ⁅x, y⁆ = z}

theorem pair_mem {W : Submodule k L} {x y : L} (hx : x ∈ W) (hy : y ∈ W) :
    ⁅x, y⁆ ∈ brackets W := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

variable (W : Submodule k L)

/-- Jacobi propagates stability on W to the bracket span. -/
theorem odd_span_stable (h : ∀ x : L, ∀ w ∈ W, ⁅x, w⁆ ∈ W ⊔ brackets W)
    (x z : L) (hz : z ∈ W ⊔ brackets W) : ⁅x, z⁆ ∈ W ⊔ brackets W := by
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [lie_add]
  apply Submodule.add_mem _ (h x w hw)
  unfold brackets at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [leibniz_lie, ← lie_skew a ⁅x, b⁆]
    exact Submodule.add_mem _ (h _ b hb) (Submodule.neg_mem _ (h _ a ha))
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ r ha

variable [LieAlgebra.IsSimple k L]

/-- Notes 03 §2 and 73 §3. Only stability on generators is needed. -/
theorem odd_span_top (hW : W ≠ ⊥) (h : ∀ x : L, ∀ w ∈ W, ⁅x, w⁆ ∈ W ⊔ brackets W) :
    W ⊔ brackets W = ⊤ := by
  let I : LieIdeal k L := ⟨W ⊔ brackets W, fun {x z} hz => odd_span_stable W h x z hz⟩
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with he | he
  · exfalso
    apply hW
    apply (Submodule.eq_bot_iff W).mpr
    intro x hx
    have hi : x ∈ I := Submodule.mem_sup_left hx
    rw [he] at hi
    exact hi
  · change I.toSubmodule = ⊤
    rw [he]
    rfl

/-- An element annihilating the odd part centralizes the whole algebra. -/
theorem odd_faithful (ht : W ⊔ brackets W = ⊤) {x : L} (h : ∀ w ∈ W, ⁅x, w⁆ = 0) :
    x = 0 := by
  apply simple_ad_injective (k := k)
  rw [map_zero]
  ext y
  rw [ad_apply, LieDerivation.zero_apply]
  have hy : y ∈ W ⊔ brackets W := by rw [ht]; trivial
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hy
  clear hy
  rw [lie_add, h w hw, zero_add]
  unfold brackets at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [leibniz_lie, h a ha, h b hb, zero_lie, lie_zero, add_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul r a _ ha => rw [lie_smul, ha, smul_zero]

/-- The eigenvalue-one space of a nonzero idempotent derivation generates L. -/
theorem idempotent_span (D : LieDerivation k L L) (hn : D ≠ 0)
    (hi : ∀ x, D (D x) = D x) :
    let U := LinearMap.ker (D.toLinearMap - LinearMap.id)
    U ⊔ brackets U = ⊤ := by
  intro U
  have mem (x : L) : x ∈ U ↔ D x = x := by
    change D x - x = 0 ↔ D x = x
    exact sub_eq_zero
  have im (x : L) : D x ∈ U := (mem _).mpr (hi x)
  apply odd_span_top
  · intro hu
    apply hn
    ext x
    exact (Submodule.eq_bot_iff U).mp hu (D x) (im x)
  · intro x w hw
    have he : ⁅x - D x, w⁆ ∈ U := by
      apply (mem _).mpr
      rw [D.apply_lie_eq_add, map_sub, hi, sub_self, (mem w).mp hw, zero_lie, add_zero]
    exact Submodule.mem_sup.mpr ⟨_, he, _, pair_mem (im x) hw, by rw [← add_lie, sub_add_cancel]⟩

end LieCharTwo
