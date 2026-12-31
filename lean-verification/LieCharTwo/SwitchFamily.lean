import LieCharTwo.SwitchForms
import LieCharTwo.SwitchOpen
import LieCharTwo.SwitchCurve

namespace LieCharTwo.SwitchFamily

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {i a : Index n} (p : Data T) (u : SwitchAxis.Axis T i) {x y : L}

open SwitchAxis

open Filter PencilOpen SwitchForms

variable (v : L) (m : v ∈ T.X i) {q : Index n → k} (P : SwitchCurve.Path q)
  (z : q i = 0) (sqv : ∀ a, ∀ x ∈ T.X a, ⁅v,⁅v,x⁆⁆ = q a • x)

include m z sqv in
theorem make (t : k) (ns : ∀ a, 1 + P.c a t ≠ 0) :
    ∃ u : Axis T i, u.v = P.u t • v ∧ u.c = fun a => P.c a t := by
  obtain ⟨D,_,e⟩ := SwitchDiagonal.realize T (fun a => P.c a t) (fun a b => P.add a b t)
  refine ⟨⟨P.u t • v,(T.X i).smul_mem _ m,fun a => P.c a t,fun a b => P.add a b t,
    P.fixed _ z _,ns,D,e,?_⟩,rfl,rfl⟩
  intro b x h
  simp only [smul_lie,lie_smul,sqv _ _ h,smul_smul,← sq,P.eq,← mul_assoc]

theorem good : ∀ᶠ t : k in cofinite, ∀ a, 1 + P.c a t ≠ 0 := by
  apply eventually_all.mpr
  intro a
  exact (Scalar.add (.inl rfl) (const 1 1) (P.poly a)).nz (by decide) (by simp [P.start])

variable [FiniteDimensional k L]

theorem opens (a b : Index n) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) (i : Index n) :
    ∀ᶠ t : k in cofinite, Function.Injective (table p b a i v (P.u t) (P.c a t) (P.c b t)) := by
  apply SwitchOpen.injective (a := 0) (fun t => table p b a i v (P.u t) (P.c a t) (P.c b t))
  · intro x
    have d := Scalar.add (.inl rfl) (const 1 1) (P.poly a)
    have h (r : Index n) : Curve k 1 (fun t => linear p r a v (P.u t) (P.c a t) x) := by
      simp only [linear,LinearMap.add_apply,LinearMap.smul_apply,pow_two]
      exact .add (.scale (d.mul d) (.point _)) (.scale (P.scale.mul P.scale) (.point _))
    simp only [table,LinearMap.add_apply,LinearMap.smul_apply]
    exact .add (h b) (.scale (P.poly b) (h i))
  simp only [table,linear,P.base,P.start,add_zero,zero_pow (by decide : 2 ≠ 0),one_pow,one_smul,zero_smul]
  exact ker_eq_bot.mp (PlaneDouble.nd p na nb ne).ker_eq_bot

include m z sqv p in
theorem generic : ∀ᶠ t : k in cofinite,
    ∃ u : Axis T i, u.v = P.u t • v ∧ u.c = (fun a => P.c a t) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b →
        CubicCriterion.RegularPair ((SwitchFrame.frame u).X a) ((SwitchFrame.frame u).X b) := by
  have g : ∀ᶠ t : k in cofinite, ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b →
      Function.Injective (table p b a i v (P.u t) (P.c a t) (P.c b t)) := by
    apply eventually_all.mpr
    intro a; apply eventually_all.mpr
    intro b
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b
    · filter_upwards [opens p v P a b h.1 h.2.1 h.2.2 i] with t ht _ _ _; exact ht
    exact Eventually.of_forall fun _ na nb ne => (h ⟨na,nb,ne⟩).elim
  filter_upwards [good P,g] with t ht r
  obtain ⟨u,e,f⟩ := make v m P z sqv t ht
  refine ⟨u,e,f,fun a b na nb ne => SwitchForms.regular p u b a v (P.u t) e ?_⟩
  rw [f]; exact r _ _ na nb ne

end LieCharTwo.SwitchFamily
