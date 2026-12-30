import LieCharTwo.DualAxes

namespace LieCharTwo.WeightForm

open Module LinearMap FanoDirections PencilTwist FullEight DualAxes

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {a b : I} {x y : L}

open scoped Classical

noncomputable def localForm (a : I) : LinearMap.BilinForm k L :=
  if a = 0 then area z else
    let j := PencilLocal.pick a
    LinearMap.mk₂ k (fun x y => p.χ j ⁅x,y⁆ / p.χ j (root z a))
      (by intros; simp only [add_lie,map_add,add_div])
      (by intros; simp only [smul_lie,map_smul,smul_eq_mul,mul_div_assoc])
      (by intros; simp only [lie_add,map_add,add_div])
      (by intros; simp only [lie_smul,map_smul,smul_eq_mul,mul_div_assoc])

theorem alternate (a : I) (x : L) : localForm z a x x = 0 := by
  by_cases n : a = 0
  · rw [localForm,if_pos n]; exact alternating z x
  simp [localForm,n]

noncomputable def part (T : Frame k L 3) (a : I) := (T.selector a).choose

theorem fixed (m : x ∈ T.X a) : part T a x = x := (T.selector a).choose_spec.1 x m

theorem kill (n : b ≠ a) (m : x ∈ T.X b) : part T a x = 0 :=
  (T.selector a).choose_spec.2 b n x m

theorem decompose (T : Frame k L 3) (x : L) : ∑ a : I, part T a x = x := by
  have t : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun v => ∑ a : I, part T a v = v)
    t ?_ (by simp) ?_
  · intro a v hv
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun b _ nb => kill (Ne.symm nb) hv),fixed hv]
  intro v w h g; simp only [map_add,Finset.sum_add_distrib,h,g]

theorem inside (T : Frame k L 3) (a : I) (x : L) : part T a x ∈ T.X a := by
  have t : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun v => part T a v ∈ T.X a) t ?_ (by simp) ?_
  · intro b v hv; by_cases e : b = a
    · subst b; rw [fixed hv]; exact hv
    rw [kill e hv]; exact Submodule.zero_mem _
  intro v w h g; rw [map_add]; exact Submodule.add_mem _ h g

noncomputable def form : LinearMap.BilinForm k L :=
  LinearMap.mk₂ k (fun x y => ∑ a, localForm z a (part T a x) (part T a y))
    (by intros; simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum])
    (by intros; simp only [map_add,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,Finset.smul_sum])

theorem alt (x : L) : form z x x = 0 := by
  change ∑ a, localForm z a (part T a x) (part T a x) = 0
  simp [alternate]

theorem symm (x y : L) : form z x y = form z y x := by
  have h := alt z (x+y)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
  rw [← sub_eq_zero,sub_eq_add_neg,PencilTable.minus]
  first | exact h | exact (add_comm _ _).trans h

theorem one (x : L) (m : y ∈ T.X a) : form z x y = localForm z a (part T a x) y := by
  change ∑ i, localForm z i (part T i x) (part T i y) = _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ n => by
    rw [kill (Ne.symm n) m,map_zero]),fixed m]

theorem same (m : x ∈ T.X a) (n : y ∈ T.X a) : form z x y = localForm z a x y := by
  rw [one z _ n,fixed m]

theorem orthogonal (e : a ≠ b) (m : x ∈ T.X a) (n : y ∈ T.X b) : form z x y = 0 := by
  rw [one z _ n,kill e m,map_zero,LinearMap.zero_apply]

theorem toral (m : x ∈ T.H) (n : y ∈ T.H) : form z x y = area z x y := by
  rw [same z (a := 0) m n,localForm,if_pos rfl]

variable [FiniteDimensional k L]

theorem bracket (ha : a ≠ 0) (m : x ∈ T.X a) (n : y ∈ T.X a) :
    ⁅x,y⁆ = form z x y • root z a := by
  rw [same z m n,localForm,if_neg ha]
  have h := PencilLocal.picked ha
  apply separate z h (T.same_mem_H m n) (T.H.smul_mem _ (mem z _))
  · rw [diagonal p m n,map_smul,isotropic,smul_zero]
  rw [map_smul,smul_eq_mul]
  exact (div_mul_cancel₀ _ (cross z h)).symm

theorem pair_root (a : I) (hx : x ∈ T.H) : form z (root z a) x = p.χ a x := by
  rw [toral z (mem z a) hx,evaluate z a hx]

theorem regular : (form z).Nondegenerate := by
  have left (v : L) (h : ∀ w, form z v w = 0) : v = 0 := by
    suffices g : ∀ a, part T a v = 0 by rw [← decompose T v]; simp [g]
    intro a
    have m := inside T a v
    have e (w : L) (hw : w ∈ T.X a) : form z (part T a v) w = 0 := by
      rw [same z m hw,← one z v hw,h]
    by_cases n : a = 0
    · subst a
      have u (i : I) : p.χ i (part T 0 v) = 0 := by
        rw [← pair_root z i m,symm,e _ (mem z _)]
      exact p.sep _ m u
    by_contra g
    obtain ⟨w,hw,t⟩ := detect p (PencilLocal.picked n) m g
    exact t (by rw [bracket z n m hw,e _ hw,zero_smul,map_zero])
  constructor
  · intro v h; exact left v h
  intro v h; exact left v (fun w => (symm z _ _).trans (h w))

end LieCharTwo.WeightForm
