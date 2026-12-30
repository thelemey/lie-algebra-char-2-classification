import Mathlib

namespace LieCharTwo.EightEquation

variable {k B : Type*} [Field k] [CharP k 2] [AddCommGroup B]
  (a b c d X m R : B →+ k) (σ : B → k) (ω : B →+ B →+ k)

def value (x : B) := a x * b x + c x * d x + σ x ^ 2 + m x * σ x

def Valid : Prop := ∀ x, value a b c d m σ x = X x * R x

def Polar : Prop := ∀ x y, σ (x+y) = σ x + σ y + ω x y

theorem two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2

omit [CharP k 2] in
theorem recover (hx : Function.Injective X) (h : Valid a b c d X m R σ) (x : B) :
    value a b c d m σ x / X x = R x := by
  by_cases hz : x = 0
  · simp [hz]
  · have hn : X x ≠ 0 := fun he => hz (hx (he.trans (map_zero X).symm))
    rw [h x, mul_comm, mul_div_cancel_right₀ _ hn]

omit [CharP k 2] in
theorem unique (hx : Function.Injective X) (h : Valid a b c d X m R σ)
    (S : B →+ k) (g : Valid a b c d X m S σ) : R = S := by
  ext x
  exact (recover a b c d X m R σ hx h x).symm.trans (recover a b c d X m S σ hx g x)

omit [CharP k 2] in
theorem test (hx : Function.Injective X) (h0 : σ 0 = 0) :
    (∃ S, Valid a b c d X m S σ) ↔
    ∀ x y, value a b c d m σ (x+y) / X (x+y) =
      value a b c d m σ x / X x + value a b c d m σ y / X y := by
  constructor
  · rintro ⟨S, h⟩ x y
    simp only [recover a b c d X m S σ hx h]
    exact map_add S x y
  · intro h
    refine ⟨⟨⟨fun x => value a b c d m σ x / X x, by simp⟩, h⟩, fun x => ?_⟩
    change _ = X x * (value a b c d m σ x / X x)
    by_cases hz : x = 0
    · simp [hz, value, h0]
    · have hn : X x ≠ 0 := fun he => hz (hx (he.trans (map_zero X).symm))
      rw [mul_div_cancel₀ _ hn]

theorem shift (h : Valid a b c d X m R σ) (u : k) :
    Valid a b c d X m (R + (u^2) • X + u • m) (fun x => σ x + u * X x) := by
  intro x
  have g := h x
  simp only [value, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul] at g ⊢
  linear_combination (norm := ring_nf) g
  simp [two]

def cross (u v : B →+ k) (x y : B) := u x * v y + u y * v x

theorem polar_eq (h : Valid a b c d X m R σ) (g : Polar σ ω) (x y : B) :
    cross a b x y + cross c d x y + ω x y ^ 2 + m x * σ y + m y * σ x +
      (m x + m y) * ω x y = cross X R x y := by
  have p := h (x+y)
  have q := h x
  have r := h y
  simp only [value, cross, map_add, g x y] at p q r ⊢
  linear_combination (norm := ring_nf) p - q - r
  simp [two]

theorem cubic (h : Valid a b c d X m R σ) (g : Polar σ ω) (x y z : B) :
    m x * ω y z + m y * ω x z + m z * ω x y = 0 := by
  have p := polar_eq a b c d X m R σ ω h g (x+y) z
  have q := polar_eq a b c d X m R σ ω h g x z
  have r := polar_eq a b c d X m R σ ω h g y z
  simp only [cross, map_add, AddMonoidHom.add_apply, g x y] at p q r
  linear_combination (norm := ring_nf) p - q - r
  simp [two]

theorem zero_case (h : Valid a b c d X 0 R σ) (g : Polar σ ω) (x y : B) :
    ω x y ^ 2 = cross a b x y + cross c d x y + cross X R x y := by
  have p := polar_eq a b c d X 0 R σ ω h g x y
  simp only [AddMonoidHom.zero_apply, zero_mul, add_zero] at p
  linear_combination (norm := ring_nf) p
  simp [two]

noncomputable def extract (j : B) : B →+ k := (m j)⁻¹ • ω j

omit [CharP k 2] in
theorem extract_apply (j x : B) : extract m ω j x = ω j x / m j := by
  change (m j)⁻¹ * ω j x = _
  rw [div_eq_mul_inv, mul_comm]

theorem wedge (h : Valid a b c d X m R σ) (g : Polar σ ω) {j : B} (hj : m j ≠ 0)
    (x y : B) : ω x y = cross m (extract m ω j) x y := by
  have p := cubic a b c d X m R σ ω h g j x y
  rw [cross, extract_apply, extract_apply]
  field_simp
  linear_combination (norm := ring_nf) p
  simp [two]

omit [CharP k 2] in
theorem ambiguity (u v : B →+ k) {j : B} (hj : m j ≠ 0)
    (he : ∀ x y, cross m u x y = cross m v x y) :
    ∃ r : k, ∀ x, v x = u x + r * m x := by
  refine ⟨(u j - v j) / m j, fun x => ?_⟩
  have t := he j x
  unfold cross at t
  field_simp
  linear_combination -t

theorem additive (g : Polar σ ω) (u : B →+ k) (hu : ∀ x y, ω x y = cross m u x y) :
    ∃ θ : B →+ k, ∀ x, σ x = θ x + m x * u x := by
  have hz : σ 0 = 0 := by
    have e := g 0 0
    simpa [CharTwo.add_self_eq_zero] using e
  let θ : B →+ k := {
    toFun := fun x => σ x + m x * u x
    map_zero' := by simp [hz]
    map_add' := by
      intro x y
      rw [g, hu, cross, map_add, map_add]
      ring_nf
      simp [two] }
  exact ⟨θ, fun x => by change σ x = σ x + m x * u x + m x * u x; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩

theorem five_pairs (h : Valid a b c d X m R σ) (u θ : B →+ k)
    (hs : ∀ x, σ x = θ x + m x * u x) (x : B) :
    a x * b x + c x * d x + θ x * (θ x + m x) + X x * R x +
      m x ^ 2 * (u x ^ 2 + u x) = 0 := by
  have t := h x
  rw [value, hs] at t
  linear_combination (norm := ring_nf) t
  simp [two]

theorem normal (h : Valid a b c d X m R σ) (g : Polar σ ω) (hm : m ≠ 0) :
    ∃ u θ : B →+ k, (∀ x y, ω x y = cross m u x y) ∧ (∀ x, σ x = θ x + m x * u x) ∧
      ∀ x, a x * b x + c x * d x + θ x * (θ x + m x) + X x * R x +
        m x ^ 2 * (u x ^ 2 + u x) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! he
    exact hm (by ext; apply he)
  have w := wedge a b c d X m R σ ω h g hj
  obtain ⟨θ, ht⟩ := additive m σ ω g _ w
  exact ⟨_, θ, w, ht, five_pairs a b c d X m R σ h _ θ ht⟩

def pair (u v : B →+ k) : B →+ B →+ k where
  toFun x := u x • v + v x • u
  map_zero' := by simp
  map_add' x y := by simp [add_smul]; abel

theorem zero_solution [PerfectRing k 2] :
    ∃ τ : B → k, ∃ J : B →+ B →+ k, Valid a b c d X 0 R τ ∧ Polar τ J ∧
      ∀ x y, J x y ^ 2 = cross a b x y + cross c d x y + cross X R x y := by
  let r := (frobeniusEquiv k 2).symm
  have hr (z : k) : (r z)^2 = z := (frobeniusEquiv k 2).apply_symm_apply z
  let Q := fun x => a x * b x + c x * d x + X x * R x
  let P := pair a b + pair c d + pair X R
  let J : B →+ B →+ k := {
    toFun := fun x => r.toAddMonoidHom.comp (P x)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }
  have h : Valid a b c d X 0 R (r ∘ Q) := by
    intro x
    rw [value, Function.comp_apply, hr]
    simp [Q, ← add_assoc, CharTwo.add_self_eq_zero]
  have g : Polar (r ∘ Q) J := by
    intro x y
    change r (Q (x+y)) = r (Q x) + r (Q y) + r (P x y)
    rw [← map_add, ← map_add]
    congr 1
    simp [Q, P, pair]
    ring
  exact ⟨_, J, h, g, zero_case a b c d X R _ J h g⟩

theorem zero_square (h : Valid a b c d X 0 R σ) (x : B) :
    σ x ^ 2 = a x * b x + c x * d x + X x * R x := by
  have t := h x
  simp only [value, AddMonoidHom.zero_apply, zero_mul, add_zero] at t
  linear_combination (norm := ring_nf) t
  simp [two]

theorem zero_unique (h : Valid a b c d X 0 R σ) (τ : B → k)
    (g : Valid a b c d X 0 R τ) : σ = τ := by
  funext x
  apply (frobenius k 2).injective
  exact (zero_square a b c d X R σ h x).trans (zero_square a b c d X R τ g x).symm

theorem zero_normalization [PerfectRing k 2] (h : Valid a b c d X 0 R σ) (g : Polar σ ω)
    (S : B →+ k) (τ : B → k) (hτ : Valid a b c d X 0 S τ) (gτ : Polar τ ω)
    {j : B} (hj : X j ≠ 0) :
    ∃ r : k, S = R + r^2 • X ∧ ∀ x, τ x = σ x + r * X x := by
  have eq (x y : B) : cross X R x y = cross X S x y := by
    apply add_left_cancel (a := cross a b x y + cross c d x y)
    exact (zero_case a b c d X R σ ω h g x y).symm.trans (zero_case a b c d X S τ ω hτ gτ x y)
  obtain ⟨z, hz⟩ := ambiguity X R S hj eq
  obtain ⟨r, hr⟩ := (frobeniusEquiv k 2).surjective z
  have hs : S = R + r^2 • X := by
    ext x
    change S x = R x + ((frobeniusEquiv k 2) r) * X x
    rw [hr, hz]
  have t := shift a b c d X 0 R σ h r
  rw [smul_zero, add_zero, ← hs] at t
  exact ⟨r, hs, congrFun (zero_unique a b c d X S τ hτ _ t)⟩

end LieCharTwo.EightEquation
