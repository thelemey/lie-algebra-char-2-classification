import LieCharTwo.PencilOpen
import LieCharTwo.PencilIsotropic

namespace LieCharTwo.SwitchCurve

open PencilOpen

variable {k I : Type*} [Field k] [CharP k 2] [AddCommGroup I] (q : I → k)

structure Path (q : I → k) where
  u : k → k
  c : I → k → k
  base : u 0 = 0
  start : ∀ i, c i 0 = 0
  surj : Function.Surjective u
  scale : Scalar 1 u
  poly : ∀ i, Scalar 1 (c i)
  add : ∀ i j t, c (i+j) t = c i t + c j t
  fixed : ∀ i, q i = 0 → ∀ t, c i t = 0
  eq : ∀ i t, c i t ^ 2 + c i t = u t ^ 2 * q i

variable [IsAlgClosed k]

theorem square_inj {x y : k} (h : x^2 = y^2) : x = y :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (PencilTable.minus y))

theorem lift (s : k) (ns : s ≠ 0) (r : I → k) (hr : ∀ i, q i = s^2 * r i ^ 2)
    (a : ∀ i j, q (i+j) = q i + q j) (p : Path fun i => r i ^ 2 + r i) :
    ∃ P : Path q, ∀ i, r i = 1 → ∃ t, P.u t = 0 ∧ P.c i t = 1 := by
  let u := fun t => (p.u t ^ 2 + p.u t) * s⁻¹
  let c := fun i t => r i * p.u t ^ 2 + p.c i t
  have two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have b (i j) : r (i+j) = r i + r j := by
    apply square_inj
    apply mul_left_cancel₀ (pow_ne_zero 2 ns)
    rw [CharTwo.add_sq,mul_add,← hr,← hr,← hr,a]
  have z (i) (m : q i = 0) : r i = 0 := by
    rw [hr] at m
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp m).resolve_left (pow_ne_zero 2 ns))
  have poly : Scalar 1 (fun t => p.u t ^ 2) := by
    simp only [pow_two]; exact p.scale.mul p.scale
  refine ⟨⟨u,c,by simp [u,p.base],by simp [c,p.base,p.start],?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro y
    obtain ⟨x,h⟩ := PencilIsotropic.root (one_ne_zero : (1 : k) ≠ 0) 1 (-(y*s))
    rw [one_mul,one_mul,← sub_eq_add_neg,sub_eq_zero] at h
    obtain ⟨t,rfl⟩ := p.surj x
    exact ⟨t,by unfold u; rw [h,mul_assoc,mul_inv_cancel₀ ns,mul_one]⟩
  · exact (Scalar.add (.inl rfl) poly p.scale).mul (const 1 s⁻¹)
  · intro i; exact Scalar.add (.inl rfl) ((const 1 (r i)).mul poly) (p.poly i)
  · intro i j t; simp only [c,p.add,b,add_mul]; ring
  · intro i m t
    have e : r i ^ 2 + r i = 0 := by simp [z i m]
    simp [c,z i m,p.fixed i e]
  · intro i t
    change (r i * p.u t ^ 2 + p.c i t)^2 + (r i * p.u t ^ 2 + p.c i t) =
      ((p.u t ^ 2 + p.u t) * s⁻¹)^2 * q i
    rw [CharTwo.add_sq,mul_pow,hr,mul_pow,CharTwo.add_sq (p.u t ^ 2),inv_pow,
      mul_assoc _ (s^2)⁻¹,← mul_assoc (s^2)⁻¹,inv_mul_cancel₀ (pow_ne_zero 2 ns),one_mul]
    have h : p.c i t ^ 2 + p.c i t = p.u t ^ 2 * (r i ^ 2 + r i) := p.eq i t
    linear_combination h + (p.u t ^ 2 * r i) * two
  intro i e
  obtain ⟨t,h⟩ := p.surj 1
  have f : r i ^ 2 + r i = 0 := by rw [e,one_pow,PencilElimination.twice (k := k)]
  refine ⟨t,?_,?_⟩
  · change u t = 0
    unfold u; rw [h,one_pow,PencilElimination.twice (k := k),zero_mul]
  change c i t = 1
  unfold c; rw [h,e,one_pow,one_mul,p.fixed i f,add_zero]

variable [Fintype I]

open scoped Classical

noncomputable def count (q : I → k) : ℕ := (Finset.univ.filter fun i => q i ≠ 0).card

theorem reduce (a : ∀ i j, q (i+j) = q i + q j) {v : I} (n : q v ≠ 0) :
    ∃ r : I → k, (∀ i j, r (i+j) = r i + r j) ∧ count r < count q ∧
      (Nonempty (Path r) → ∃ P : Path q, ∃ t, P.u t = 0 ∧ P.c v t = 1) := by
  obtain ⟨s,e⟩ := IsAlgClosed.exists_pow_nat_eq (q v) (by decide : 0 < 2)
  have ns : s ≠ 0 := fun h => n (by rw [← e,h]; simp)
  choose b f using fun i => IsAlgClosed.exists_pow_nat_eq (q i / q v) (by decide : 0 < 2)
  have g : b v = 1 := square_inj (by rw [f,div_self n,one_pow])
  have t (i j) : b (i+j) = b i + b j := by
    apply square_inj; rw [CharTwo.add_sq,f,f,f,a,add_div]
  let r (i) := b i ^ 2 + b i
  have z : r v = 0 := by unfold r; rw [g,one_pow,PencilElimination.twice (k := k)]
  refine ⟨r,?_,?_,?_⟩
  · intro i j
    simp only [r,t,CharTwo.add_sq]; ac_rfl
  · unfold count
    apply Finset.card_lt_card
    constructor
    · intro i h
      rw [Finset.mem_filter] at h ⊢
      refine ⟨h.1,fun u => h.2 ?_⟩
      have m := sq_eq_zero_iff.mp ((f i).trans (by rw [u,zero_div]))
      simp [r,m]
    intro h
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v,n⟩))).2 z
  rintro ⟨p⟩
  obtain ⟨P,h⟩ := lift q s ns b (fun i => by rw [e,f,mul_div_cancel₀ _ n]) a p
  exact ⟨P,h v g⟩

theorem exists_path (q : I → k) (a : ∀ i j, q (i+j) = q i + q j) : Nonempty (Path q) := by
  by_cases z : ∀ i, q i = 0
  · exact ⟨⟨id,fun _ _ => 0,rfl,fun _ => rfl,Function.surjective_id,param 1,
      fun i => const 1 0,by simp,by simp,by simp [z]⟩⟩
  obtain ⟨v,n⟩ := not_forall.mp z
  obtain ⟨r,b,h,f⟩ := reduce q a n
  obtain ⟨P,_⟩ := f (exists_path r b)
  exact ⟨P⟩
termination_by count q
decreasing_by exact h

theorem switch (a : ∀ i j, q (i+j) = q i + q j) {v : I} (n : q v ≠ 0) :
    ∃ P : Path q, ∃ t, P.u t = 0 ∧ P.c v t = 1 := by
  obtain ⟨r,b,_,f⟩ := reduce q a n
  exact f (exists_path r b)

end LieCharTwo.SwitchCurve
