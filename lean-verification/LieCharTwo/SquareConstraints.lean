import LieCharTwo.PairMinor

namespace LieCharTwo.SquareConstraints

open Module LinearMap

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

/-- The two sides of (5) after substituting the equation of the toral lift. -/
theorem eliminate {Qy Qh a e q l t p : k} (lift : l^2 + t = Qh)
    (mixed : Qy + a^2 + q*t + (e+l)^2*q = p) : Qy + q*Qh = a^2 + e^2*q + p := by
  rw [CharTwo.add_sq] at mixed
  rw [← lift, ← mixed]
  ring_nf
  simp [show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2]

/-- The difference of two refinements of the same polar form is a square. -/
theorem difference [IsAlgClosed k] (Q R : V → k)
    (polar : ∀ x y, Q (x+y) - Q x - Q y = R (x+y) - R x - R y)
    (sqQ : ∀ c : k, ∀ x, Q (c • x) = c^2 * Q x)
    (sqR : ∀ c : k, ∀ x, R (c • x) = c^2 * R x) :
    ∃ u : Dual k V, ∀ x, (u x)^2 = Q x - R x := by
  choose f hf using fun x => IsAlgClosed.exists_pow_nat_eq (Q x - R x) (by decide : 0 < 2)
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro x y
    apply frobenius_inj k 2
    change (f (x+y))^2 = (f x + f y)^2
    rw [CharTwo.add_sq, hf, hf, hf]
    linear_combination polar x y
  · intro c x
    apply frobenius_inj k 2
    change (f (c • x))^2 = (c * f x)^2
    rw [mul_pow, hf, hf, sqQ, sqR, mul_sub]

/-- Subtracting (5) gives precisely the homogeneous row (6). -/
theorem vanish {Q R : V → k} {u : Dual k V} (hu : ∀ x, (u x)^2 = Q x - R x)
    {y h : V} {s : k} (eq : Q y + s^2*Q h = R y + s^2*R h) : u (y + s • h) = 0 := by
  apply frobenius_inj k 2
  change (u (y + s • h))^2 = (0 : k)^2
  rw [map_add, map_smul, smul_eq_mul, CharTwo.add_sq, mul_pow, hu, hu]
  linear_combination eq

abbrev I := Fin 59
abbrev J := Fin 8

def free : J → I := ![0,1,3,4,27,28,29,30]

/-- Columns of the quotient map. Each octal digit is a field code as in note 249. -/
def data : I → ℕ :=
  ![0o10000000, 0o01000000, 0, 0o00100000, 0o00010000, 0o06670000,
    0, 0, 0, 0o12000000, 0, 0,
    0, 0, 0o12000000, 0o51000000, 0, 0,
    0, 0, 0o51000000, 0o67000000, 0, 0,
    0, 0, 0o67000000, 0o00001000, 0o00000100, 0o00000010,
    0o00000001, 0o00001000, 0o00000100, 0o00000010, 0o00000001, 0o00001000,
    0o00000100, 0o00000010, 0o00000001, 0o00001000, 0o00000100, 0o00000010,
    0o00000001, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]

def digit (i : I) (j : J) : PairMinor.F :=
  ⟨data i / 8 ^ (7-j.val) % 8, Nat.mod_lt _ (by decide)⟩

theorem columns : ∀ i j : J, digit (free i) j = if j = i then 1 else 0 := by decide +kernel

variable (z : k)

noncomputable def project : (I → k) →ₗ[k] (J → k) :=
  Fintype.linearCombination k fun i j => PairMinor.val z (digit i j)

noncomputable def sectionMap : (J → k) →ₗ[k] (I → k) :=
  Fintype.linearCombination k fun j => Pi.single (free j) 1

section

omit [CharP k 2]

theorem on_free (i : J) : project z (Pi.single (free i) 1) = Pi.single i 1 := by
  simp [project, Fintype.linearCombination_apply, Pi.single_apply]
  ext j
  rw [columns, Pi.single_apply]
  split <;> rfl

theorem right_inverse (x : J → k) : project z (sectionMap x) = x := by
  rw [sectionMap, Fintype.linearCombination_apply, map_sum]
  ext j
  simp [map_smul, on_free, Finset.sum_apply, Pi.single_apply]

noncomputable abbrev D := ker (project z)

theorem dim : finrank k (D z) = 51 := by
  have t := (project z).finrank_range_add_finrank_ker
  have h : Function.Surjective (project z) := fun x => ⟨sectionMap x, right_inverse z x⟩
  rw [range_eq_top.mpr h, finrank_top, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin] at t
  unfold D
  omega

theorem annihilator : finrank k (D z).dualAnnihilator = 8 := by
  have t := Subspace.finrank_add_finrank_dualAnnihilator_eq (D z)
  rw [dim, finrank_pi, Fintype.card_fin] at t
  omega

theorem determined (u : Dual k (I → k)) (hu : u ∈ (D z).dualAnnihilator)
    (x : I → k) : u x = ∑ i, project z x i * u (Pi.single (free i) 1) := by
  have t : x - sectionMap (project z x) ∈ D z := by
    rw [D, mem_ker, map_sub, right_inverse, sub_self]
  have e := (Submodule.mem_dualAnnihilator _).mp hu _ t
  rw [map_sub, sub_eq_zero, sectionMap, Fintype.linearCombination_apply, map_sum] at e
  simpa only [map_smul, smul_eq_mul] using e

end

/-- The input about the tori is isolated in the inclusion of D in the span of (6). -/
theorem unique [IsAlgClosed k] {α : Type*} (y h : α → I → k) (s : α → k)
    (cover : D z ≤ Submodule.span k (Set.range fun i => y i + s i • h i))
    (Q R : (I → k) → k)
    (polar : ∀ x y, Q (x+y) - Q x - Q y = R (x+y) - R x - R y)
    (sqQ : ∀ c : k, ∀ x, Q (c • x) = c^2 * Q x)
    (sqR : ∀ c : k, ∀ x, R (c • x) = c^2 * R x)
    (eq : ∀ i, Q (y i) + s i^2*Q (h i) = R (y i) + s i^2*R (h i))
    (same : ∀ i, Q (Pi.single (free i) 1) = R (Pi.single (free i) 1)) : Q = R := by
  obtain ⟨u,hu⟩ := difference Q R polar sqQ sqR
  have inc : D z ≤ ker u := by
    apply cover.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact vanish hu (eq i)
  have hz (i : J) : u (Pi.single (free i) 1) = 0 := by
    apply frobenius_inj k 2
    change (u (Pi.single (free i) 1))^2 = (0 : k)^2
    rw [hu, same, sub_self, zero_pow (by decide)]
  funext x
  apply sub_eq_zero.mp
  rw [← hu, determined z u ((Submodule.mem_dualAnnihilator _).mpr fun _ hx => inc hx)]
  simp [hz]

end LieCharTwo.SquareConstraints
