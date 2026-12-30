import LieCharTwo.ToralRank

namespace LieCharTwo.FrameDiagonal

open Module LinearMap

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {n : ℕ} (T : Frame k L n) (self : T.SelfCentralizing)

include self in
theorem toral : T.H.map (ad k L) ≤ Submodule.span k (Set.range T.op) := by
  rintro _ ⟨x,hx,rfl⟩
  apply self
  refine ⟨ad_mem _,fun i => ?_⟩
  rw [bracket_ad,hx i]; simp

variable [LieAlgebra.IsSimple k L]

include self in
theorem onto [FiniteDimensional k L] (d : finrank k T.H = n) : T.H.map (ad k L) = Submodule.span k (Set.range T.op) := by
  apply Submodule.eq_of_le_of_finrank_eq (toral T self)
  rw [← (T.H.equivMapOfInjective (ad k L) simple_ad_injective).finrank_eq,
    finrank_span_eq_card T.independent,Fintype.card_fin,d]

include self in
theorem all_characters : ∃ χ : Index n → L →ₗ[k] k,
    (∀ i j x, χ (i+j) x = χ i x + χ j x) ∧
    (∀ x ∈ T.H, (∀ i, χ i x = 0) → x = 0) ∧
    ∀ x ∈ T.H, ∀ i, ∀ y ∈ T.X i, ⁅x,y⁆ = χ i x • y := by
  obtain ⟨p,hp,_⟩ := T.coordinates
  let χ (a : Index n) : L →ₗ[k] k := ∑ i, scalar k (a i) • ((proj i).comp (p.comp (ad k L)))
  have eval (x : L) (a : Index n) : χ a x = ∑ i, scalar k (a i) * p (ad k L x) i := by
    simp [χ,LinearMap.sum_apply]
  have act (x : L) (hx : x ∈ T.H) (a : Index n) (y : L) (hy : y ∈ T.X a) : ⁅x,y⁆ = χ a x • y := by
    rw [eval,← ad_apply (k := k)]
    have m := toral T self (show ad k L x ∈ T.H.map (ad k L) from ⟨_,hx,rfl⟩)
    generalize ad k L x = D at m ⊢
    induction m using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      simp [hp,hy i]
    | zero => simp
    | add u v _ _ hu hv => simp [hu,hv,mul_add,Finset.sum_add_distrib,add_smul]
    | smul c u _ hu =>
      simp only [LieDerivation.smul_apply,hu,map_smul,Pi.smul_apply,smul_eq_mul,smul_smul]
      rw [Finset.mul_sum]; simp only [mul_left_comm]
  refine ⟨χ,?_,?_,act⟩
  · intro a b x; simp [eval,add_mul,Finset.sum_add_distrib]
  intro x hx z
  apply (injective_iff_map_eq_zero _).mp (simple_ad_injective (k := k))
  apply LieDerivation.ext
  intro y
  have t : y ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  change ad k L x y = 0
  refine Submodule.iSup_induction T.X (motive := fun v => ad k L x v = 0) t ?_ (map_zero _) ?_
  · intro a v hv; rw [ad_apply,act x hx a v hv,z,zero_smul]
  intro u v hu hv; rw [map_add,hu,hv,add_zero]

include self in
theorem characters : ∃ χ : Index n → L →ₗ[k] k,
    (∀ x ∈ T.H, ∀ i j, χ (i+j) x = χ i x + χ j x) ∧
    (∀ x ∈ T.H, (∀ i, χ i x = 0) → x = 0) ∧
    ∀ x ∈ T.H, ∀ i, ∀ y ∈ T.X i, ⁅x,y⁆ = χ i x • y := by
  obtain ⟨χ,a,e,t⟩ := all_characters T self
  exact ⟨χ,fun x _ i j => a i j x,e,t⟩

theorem generated : T.H ≤ Submodule.span k
    {z : L | ∃ (r : Index n) (x y : T.X r), ⁅(x : L),(y : L)⁆ = z} := by
  let S := Submodule.span k {z : L | ∃ (r : Index n) (x y : T.X r), ⁅(x : L),(y : L)⁆ = z}
  obtain ⟨P,idP,kill⟩ := T.selector 0
  have weights (x : L) : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  have all (x y : L) : P ⁅x,y⁆ ∈ S := by
    refine Submodule.iSup_induction T.X (motive := fun v => P ⁅v,y⁆ ∈ S) (weights x) ?_ (by simp) ?_
    · intro a v hv
      refine Submodule.iSup_induction T.X (motive := fun w => P ⁅v,w⁆ ∈ S) (weights y) ?_ (by simp) ?_
      · intro b w hw
        have m := T.bracket_mem hv hw
        by_cases e : a+b = 0
        · rw [e] at m
          have f : a = b := by
            have q : b+b = 0 := by
              funext i; simp only [Pi.add_apply,Pi.zero_apply]
              exact (show ∀ x : ZMod 2, x+x = 0 by decide) _
            exact add_right_cancel (e.trans q.symm)
          subst b
          rw [idP _ m]
          exact Submodule.subset_span ⟨a,⟨v,hv⟩,⟨w,hw⟩,rfl⟩
        rw [kill _ e _ m]; exact S.zero_mem
      intro u w hu hw; rw [lie_add,map_add]; exact S.add_mem hu hw
    intro u v hu hv; rw [add_lie,map_add]; exact S.add_mem hu hv
  let U : LieIdeal k L := { S.comap P with lie_mem := fun {x y} _ => all x y }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top U with e|e
  · exfalso
    apply LieAlgebra.IsSimple.non_abelian k (L := L)
    constructor
    intro x y
    have g : ⁅x,y⁆ ∈ U := all x y
    rw [e] at g
    exact g
  intro x hx
  have t : x ∈ U := by rw [e]; trivial
  change P x ∈ S at t
  rw [idP x hx] at t
  exact t

end LieCharTwo.FrameDiagonal
