import Mathlib

namespace LieCharTwo.SpinObstruction

variable {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]

local notation "E" => Module.End k M

omit [CharP k 2] in
theorem cancel {K : E} {s : k} (h : K*K = s • (1 : E)) (hs : s ≠ 0)
    {X Y : E} (g : K*X = K*Y) : X = Y := by
  have t := congrArg (fun Z : E => K*Z) g
  simp only [← mul_assoc, h, smul_mul_assoc, one_mul] at t
  exact smul_right_injective E hs t

omit [CharP k 2] in
theorem quotient_square {K J R : E} {s t : k} (hk : K*K = s • (1 : E)) (hs : s ≠ 0)
    (hj : J*J = t • (1 : E)) (hc : K*J = J*K) (hr : K*R = J) :
    R*R = (s⁻¹*t) • (1 : E) := by
  have cr : K*R = R*K := by
    apply cancel hk hs
    rw [← mul_assoc K R K, hr, hc]
  have q : K*(K*(R*R)) = J*J := by
    rw [← mul_assoc K R R, cr, ← mul_assoc, ← mul_assoc K R K, mul_assoc (K*R) K R, hr]
  apply cancel hk hs
  apply cancel hk hs
  rw [q, hj, ← mul_assoc, hk, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel_left₀ hs]

omit [CharP k 2] in
theorem projector {K J R D A : E} {s γ : k} (hk : K*K = s • (1 : E)) (hs : s ≠ 0)
    (hr : K*R = J) (hd : D*K = K*D + J) (hj : D*J = J*D + J)
    (ha : D*A = A*D + A) (hg : γ ≠ 0)
    (hb : D*(R + γ⁻¹ • A) = (R + γ⁻¹ • A)*D) :
    A = γ • (R*R - R) := by
  have t : D*R + R*R = R*D + R := by
    apply cancel hk hs
    rw [mul_add, mul_add, ← mul_assoc K R D, ← mul_assoc K R R, hr, ← hj, ← hr,
      ← mul_assoc D K R, hd, add_mul, mul_assoc K D R, hr]
  rw [mul_add, mul_smul_comm, ha, smul_add, add_mul, smul_mul_assoc, add_comm (γ⁻¹ • (A*D)),
    ← add_assoc, add_left_inj] at hb
  have e : R*R - R = γ⁻¹ • A := by
    rw [sub_eq_iff_eq_add]
    apply add_left_cancel (a := D*R)
    rw [t, ← add_assoc, hb]
  rw [e, smul_inv_smul₀ hg]

theorem scalar {R A : E} {c γ : k} (hr : R*R = c • (1 : E))
    (ha : A = γ • (R*R - R)) : A*A = (γ^2*(c^2+c)) • (1 : E) := by
  have h : c • R + c • R = 0 := by
    rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  rw [ha, hr, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_sub, hr,
    smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [show c • c • (1 : E) - c • R - (c • R - c • 1) = c • c • 1 + c • 1 by
    rw [sub_sub_eq_add_sub, add_sub_right_comm, sub_sub, h, sub_zero]]
  rw [pow_two, pow_two, mul_smul, mul_smul, add_smul, mul_smul]

omit [CharP k 2] in
theorem eigen {H : E} {r a : k} (h : H = r • (1 : E)) {u : M}
    (hu : u ≠ 0) (he : H u = a • u) : r = a := by
  rw [h] at he
  exact smul_left_injective k hu he

theorem obstruction {K J D A H : E} {s t γ ρ a b : k} {u v : M}
    (hk : K*K = s • (1 : E)) (hs : s ≠ 0) (hj : J*J = t • (1 : E)) (hc : K*J = J*K)
    (hd : D*K = K*D + J) (hdj : D*J = J*D + J) (ha : D*A = A*D + A) (hg : γ ≠ 0)
    (hb : ∀ R : E, K*R = J → D*(R + γ⁻¹ • A) = (R + γ⁻¹ • A)*D)
    (hq : A*A = H + ρ • (1 : E)) (hu : u ≠ 0) (hv : v ≠ 0)
    (eu : H u = a • u) (ev : H v = b • v) (hne : a ≠ b) : False := by
  let R := s⁻¹ • (K*J)
  have hr : K*R = J := by
    unfold R
    rw [mul_smul_comm, ← mul_assoc, hk, smul_mul_assoc, one_mul, inv_smul_smul₀ hs]
  have g := scalar (quotient_square hk hs hj hc hr) (projector hk hs hr hd hdj ha hg (hb R hr))
  rw [hq, ← eq_sub_iff_add_eq, ← sub_smul] at g
  exact hne ((eigen g hu eu).symm.trans (eigen g hv ev))

theorem centralizes {K J R X A : E} {s γ l : k}
    (hk : K*K = s • (1 : E)) (hs : s ≠ 0) (hr : K*R = J) (hg : γ ≠ 0)
    (hx : X*K = K*X + l • K) (hj : X*J = J*X + l • (K-J))
    (ha : X*A = A*X + (γ*l) • (1 : E)) :
    X*(R + γ⁻¹ • A) = (R + γ⁻¹ • A)*X := by
  have twice (Y : E) : Y + Y = 0 := by
    simpa only [add_smul, one_smul, zero_smul] using
      congrArg (fun c : k => c • Y) (CharTwo.add_self_eq_zero (1 : k))
  have t : X*R = R*X + l • (1 : E) := by
    apply cancel hk hs
    have g := congrArg (fun Y : E => Y*R) hx
    change X*K*R = (K*X + l • K)*R at g
    rw [mul_assoc, hr, hj, add_mul, smul_mul_assoc, hr, mul_assoc, smul_sub,
      sub_eq_add_neg, neg_eq_of_add_eq_zero_left (twice (l • J)), ← add_assoc, add_right_cancel_iff] at g
    rw [mul_add, ← mul_assoc K R X, hr, mul_smul_comm, mul_one, g]
  rw [mul_add, t, mul_smul_comm, ha, smul_add, smul_smul, inv_mul_cancel_left₀ hg,
    add_mul, smul_mul_assoc, add_add_add_comm, twice, add_zero]

omit [CharP k 2] in
theorem block_commute {β : Type*} (V : β → Submodule k M) (span : (⨆ i, V i) = ⊤)
    {Y D : E} (hd : ∀ i, ∀ x ∈ V i, D x ∈ V i)
    (hy : ∀ i, ∃ c : k, ∀ x ∈ V i, Y x = c • x) : D*Y = Y*D := by
  have t : (⨆ i, V i) ≤ LinearMap.ker (D*Y - Y*D) := by
    apply iSup_le
    intro i x hx
    obtain ⟨c, hc⟩ := hy i
    change D (Y x) - Y (D x) = 0
    rw [hc _ hx, hc _ (hd i x hx), map_smul, sub_self]
  rw [span] at t
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique t))

theorem block_obstruction {ι : Type*} (X : ι → E) (l : ι → k)
    {K J D A H : E} {s t γ ρ a b : k} {u v : M}
    (hk : K*K = s • (1 : E)) (hs : s ≠ 0) (hj : J*J = t • (1 : E)) (hc : K*J = J*K)
    (hd : D*K = K*D + J) (hdj : D*J = J*D + J) (ha : D*A = A*D + A) (hg : γ ≠ 0)
    (hx : ∀ i, X i*K = K*X i + l i • K) (hw : ∀ i, X i*J = J*X i + l i • (K-J))
    (hy : ∀ i, X i*A = A*X i + (γ*l i) • (1 : E))
    {β : Type*} (V : β → Submodule k M) (span : (⨆ i, V i) = ⊤)
    (presD : ∀ i, ∀ x ∈ V i, D x ∈ V i)
    (pres : ∀ R : E, K*R = J → ∀ i, ∀ x ∈ V i, (R + γ⁻¹ • A) x ∈ V i)
    (blocks : ∀ Y : E, (∀ i, X i*Y = Y*X i) → (∀ i, ∀ x ∈ V i, Y x ∈ V i) →
      ∀ i, ∃ c : k, ∀ x ∈ V i, Y x = c • x)
    (hq : A*A = H + ρ • (1 : E)) (hu : u ≠ 0) (hv : v ≠ 0)
    (eu : H u = a • u) (ev : H v = b • v) (hne : a ≠ b) : False :=
  obstruction hk hs hj hc hd hdj ha hg
    (fun R hr => block_commute V span presD (blocks _
      (fun i => centralizes hk hs hr hg (hx i) (hw i) (hy i)) (pres R hr))) hq hu hv eu ev hne

end LieCharTwo.SpinObstruction
