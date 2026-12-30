import LieCharTwo.WeightForm

namespace LieCharTwo.InvariantEight

open Module LinearMap FanoDirections PencilTwist FullEight DualAxes WeightForm

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {a b c : I} {x y w : L}

theorem trivial_weight (p : Data T) (hx : x ∈ T.H) : p.χ 0 x = 0 := by
  have t := p.add x hx 0 0
  rw [zero_add] at t
  exact (add_left_cancel ((add_zero (p.χ 0 x)).trans t)).symm

theorem abelian (p : Data T) (hx : x ∈ T.H) (hy : y ∈ T.H) : ⁅x,y⁆ = 0 := by
  rw [p.act x hx 0 y hy,trivial_weight p hx,zero_smul]

variable [FiniteDimensional k L]

theorem tor (hx : x ∈ T.H) (hy : y ∈ T.X a) (hw : w ∈ T.X a) :
    form z x ⁅y,w⁆ = p.χ a x * form z y w := by
  by_cases n : a = 0
  · subst a
    rw [abelian p hy hw,map_zero,trivial_weight p hx,zero_mul]
  rw [WeightForm.symm,bracket z n hy hw,map_smul,LinearMap.smul_apply,smul_eq_mul,
    pair_root z a hx,mul_comm]

theorem triangle (m : Pair a b) (e : a+b = c)
    (hx : x ∈ T.X a) (hy : y ∈ T.X b) (hw : w ∈ T.X c) :
    form z ⁅x,y⁆ w = form z x ⁅y,w⁆ := by
  obtain ⟨_,u,f,_,g⟩ := PencilTable.line m e
  have hxy := T.bracket_mem hx hy
  have hyw := T.bracket_mem hy hw
  have hxw := T.bracket_mem hx hw
  rw [e] at hxy
  rw [f] at hyw
  rw [g] at hxw
  have h := congrArg (p.χ b) (lie_lie x y w)
  rw [bracket z u.1 hxy hw,bracket z m.1 hx hyw,bracket z m.2.1 hy hxw,map_sub,
    map_smul,map_smul,map_smul,isotropic,smul_zero,sub_zero,← e,roots,map_add,isotropic,add_zero] at h
  exact mul_right_cancel₀ (cross z m) h

theorem on_weights (hx : x ∈ T.X a) (hy : y ∈ T.X b) (hw : w ∈ T.X c) :
    form z ⁅x,y⁆ w = form z x ⁅y,w⁆ := by
  by_cases e : a+b = c
  · subst c
    by_cases na : a = 0
    · subst a
      rw [zero_add] at hw
      rw [p.act _ hx _ _ hy,map_smul,LinearMap.smul_apply,smul_eq_mul,tor z hx hy hw]
    by_cases nb : b = 0
    · subst b
      rw [add_zero] at hw
      rw [← lie_skew x y,p.act _ hy _ _ hx,p.act _ hy _ _ hw,map_neg,LinearMap.neg_apply,
        map_smul,LinearMap.smul_apply,map_smul,PencilTable.minus]
    by_cases eq : a = b
    · subst b
      rw [PencilSwitch.cancel] at hw
      rw [WeightForm.symm,tor z hw hx hy,← lie_skew y w,p.act _ hw _ _ hy,map_neg,
        map_smul,smul_eq_mul,PencilTable.minus]
    exact triangle z ⟨na,nb,eq⟩ rfl hx hy hw
  have f : a ≠ b+c := by
    intro g
    apply e
    rw [g,add_right_comm,PencilSwitch.cancel,zero_add]
  rw [orthogonal z e (T.bracket_mem hx hy) hw,orthogonal z f hx (T.bracket_mem hy hw)]

theorem invariant (x y w : L) : form z ⁅x,y⁆ w = form z x ⁅y,w⁆ := by
  have span (v : L) : v ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun v => form z ⁅v,y⁆ w = form z v ⁅y,w⁆)
    (span x) ?_ (by simp) (by intros; simp only [add_lie,map_add,LinearMap.add_apply, *])
  intro a u hu
  refine Submodule.iSup_induction T.X (motive := fun v => form z ⁅u,v⁆ w = form z u ⁅v,w⁆)
    (span y) ?_ (by simp) (by intros; simp only [lie_add,add_lie,map_add,LinearMap.add_apply, *])
  intro b v hv
  refine Submodule.iSup_induction T.X (motive := fun t => form z ⁅u,v⁆ t = form z u ⁅v,t⁆)
    (span w) ?_ (by simp) (by intros; simp only [lie_add,map_add, *])
  intro c t ht
  exact on_weights z hu hv ht

end LieCharTwo.InvariantEight
