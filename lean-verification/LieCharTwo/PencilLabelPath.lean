import LieCharTwo.PencilOpen

namespace LieCharTwo.PencilLabelPath

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilRange PencilGeneric PencilMaximum PencilOpen

variable {k V U : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

noncomputable def shift (A : End k V) (a : k) := A + a • (1 : End k V)

theorem square (A : End k V) (a : k) : shift A a ^ 2 = shift (A^2) (a^2) := by
  apply LinearMap.ext
  intro x
  simp only [shift,sq,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    map_add,map_smul,smul_add,mul_smul]
  linear_combination (norm := abel) PencilElimination.twice (k := k) (a • A x)

theorem extract (A : End k V) (a : k) (h : shift A a ^ 4 = 0) (x : V) : (A^4) x = a^4 • x := by
  rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,square,square,← pow_mul,← pow_mul] at h
  have t := DFunLike.congr_fun h x
  change (A^4) x + a^4 • x = 0 at t
  exact add_right_cancel (t.trans (PencilElimination.twice (k := k) (a^4 • x)).symm)

theorem label [IsAlgClosed k] [Nontrivial V] (A B : End k V) :
    ∃ f : k → k, Scalar 4 f ∧ ∀ t a, shift (A + t^2 • B) a ^ 4 = 0 → f t = a := by
  obtain ⟨x,nx⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ'⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k V x)
    (LinearMap.ker_eq_bot.mpr (smul_left_injective k nx))
  have hφ : φ x = 1 := by simpa using DFunLike.congr_fun hφ' 1
  let w := fun t : k => φ (((A + t^2 • B)^4) x)
  choose f hf using fun t => IsAlgClosed.exists_pow_nat_eq (w t) (by decide : 0 < 4)
  obtain ⟨p,hp⟩ := (power A B x 4).eval (.inl rfl) φ
  refine ⟨f,⟨p,fun t => (hf t).trans ((pow_one _).symm.trans (hp t))⟩,?_⟩
  intro t a ha
  have e := hf t
  unfold w at e
  rw [extract _ _ ha,map_smul,hφ,smul_eq_mul,mul_one] at e
  have h : (f t + a)^4 = 0 := by rw [PencilOpen.fourth,e,PencilElimination.twice (k := k)]
  exact (PencilTable.minus _).symm.trans (neg_eq_of_add_eq_zero_right (eq_zero_of_pow_eq_zero h))

omit [CharP k 2] in
theorem transfer (e : V ≃ₗ[k] U) (A : End k V) (B : End k U) (h : ∀ x, e (A x) = B (e x))
    (a : k) (n : ℕ) (x : V) : e ((shift A a ^ n) x) = (shift B a ^ n) (e x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (shift B a),mul_apply_eq_comp,mul_apply_eq_comp]
    change e (A _ + a • _) = B _ + a • _
    rw [map_add,map_smul,h,ih,one_apply_eq_self,ih,one_apply_eq_self]

variable {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l r : I}

noncomputable def centered (i j l : I) := shift (op (family T i) j l) (p.β i l / p.β i j)

theorem normalize (ij : Pair i j) (l : I) : N p i j l = p.β i j ^ 2 • centered p i j l := by
  have neg (x : End k (W i)) : -x = x := neg_eq_of_add_eq_zero_right (PencilElimination.twice (k := k) x)
  rw [part_eq p ij,PencilPart.part,sub_eq_add_neg,neg]
  rfl

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

theorem nil (g : PencilLabels.Free i j l) : (centered p i j l)^4 = 0 := by
  have t := PencilLocal.fourth p d (first g)
  rw [axis_eq p g,normalize p (first g),smul_pow] at t
  exact (smul_eq_zero.mp t).resolve_left (pow_ne_zero _ (pow_ne_zero _ (p.nz _ _ (first g))))

theorem test (g : PencilLabels.Free i j l) (ir : Pair i r) :
    Visible p i r ↔ ∃ x, T.q i r ((centered p i j l ^ 3) x) ≠ 0 := by
  have e (x : W i) : (der p i (proj p i x)).val = (p.β i j ^ 2)^3 • (centered p i j l ^ 3) x := by
    change (mainOp p i * M p i) x = _
    rw [← (powers p d (first g)).2,axis_eq p g,normalize p (first g),smul_pow,LinearMap.smul_apply]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨x,rfl⟩ := onto p v
    rw [e,hom T ir] at hv
    exact ⟨x,right_ne_zero_of_mul hv⟩
  · rintro ⟨x,hx⟩
    refine ⟨proj p i x,?_⟩
    rw [e,hom T ir]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ (p.nz _ _ (first g))))) hx

end LieCharTwo.PencilLabelPath
