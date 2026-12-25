import LieCharTwo.Note25

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- The restricted square of a homogeneous vector is in the zero space. -/
theorem square_big {d : ℕ} (big : 1 < d) (rank : HasRank k L 2) (full : T.Full d) {x : L} (hx : x ∈ T.X a) :
    ∃ t : T.H, ∀ v : L, ⁅t.val,v⁆ = ⁅x,⁅x,v⁆⁆ := by
  have m : square (ad k L x) ∈ (envelope k L).toSubmodule := square_mem (ad_mem x)
  rw [(T.restricted_iff_big rank full).mpr big] at m
  obtain ⟨t,ht⟩ := m
  have h : t ∈ T.H := by
    intro i
    simp only [Pi.zero_apply,map_zero,zero_smul]
    apply simple_ad_injective (k := k)
    rw [← bracket_ad,ht,map_zero,← lie_skew,square_ad_centralizes hx i,neg_zero]
  refine ⟨⟨t,h⟩,fun v => ?_⟩
  change ⁅t,v⁆ = _
  rw [← ad_apply (k := k) t,ht,square_apply,ad_apply,ad_apply]

theorem action_alt_big {d : ℕ} (big : 1 < d) (rank : HasRank k L 2) (full : T.Full d) (ha : a ≠ 0)
    {t x : L} (ht : t ∈ T.H) (hx : x ∈ T.X a) : C.B ⁅t,x⁆ x = 0 := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  obtain ⟨u,hu⟩ := square_big big rank full hx
  have h : ⁅t,x⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) ht hx
  rw [← C.eval hb ha ab.symm _ h _ hx,swap_lie k ⁅t,x⁆,swap_lie k t x,← hu,C.derived hb _ u.2 _ ht]

omit [IsAlgClosed k] in
theorem even_action (ha : a ≠ 0) (D : End k (T.X a)) (diag : ∀ x, C.B (D x) x = 0) :
    Even (finrank k (LinearMap.range D)) := by
  have sym (x y : T.X a) : C.B (D x) y = C.B (D y) x := by
    have h := diag (x+y)
    simp only [map_add,Submodule.coe_add,LinearMap.add_apply,diag,zero_add,add_zero] at h
    symm
    exact (eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left
      (by rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]))
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl (LinearMap.ker D)
  have dim : finrank k (LinearMap.range D) = finrank k Y := by
    have := Submodule.finrank_add_eq_of_isCompl hY
    have := D.finrank_range_add_finrank_ker
    omega
  let F : LinearMap.BilinForm k Y := ((C.B.restrict (T.X a)).comp D LinearMap.id).restrict Y
  have alt : F.IsAlt := fun x => diag x.val
  have nondeg (x : Y) (hx : ∀ y, F x y = 0) : x = 0 := by
    apply Subtype.ext
    apply (Submodule.disjoint_def.mp hY.disjoint) _ _ x.2
    apply LinearMap.mem_ker.mpr
    apply (C.forms.nd a ha).1
    intro y
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp
      (by rw [hY.sup_eq_top]; trivial : y ∈ LinearMap.ker D ⊔ Y)
    have e : D u = 0 := hu
    change C.B (D x.val) (u+w) = 0
    rw [map_add,sym x.val u,e,Submodule.coe_zero,map_zero,LinearMap.zero_apply,zero_add]
    exact hx ⟨w,hw⟩
  have nd : F.Nondegenerate := ⟨nondeg,fun x hx => nondeg x fun y => alt.isRefl _ _ (hx y)⟩
  have h : StrictFamily (fun _ : Unit => (0 : End k Y)) := by
    refine ⟨fun n => if n = 0 then ⊥ else ⊤,by simp,⟨1,by simp⟩,?_⟩
    intros; exact Submodule.zero_mem _
  rw [dim]; exact h.even alt nd (by intros; simp)

variable (rank : HasRank k L 2) (full : T.Full 4)
include rank full

theorem rank_two_action (ha : a ≠ 0) (z : C.N) (nz : C.actionN a z ≠ 0) :
    finrank k (LinearMap.range (C.actionN a z)) = 2 := by
  obtain ⟨x,hx,nx,h⟩ := C.common ha
  have e : C.actionN a z ⟨x,hx⟩ = 0 := by
    apply Subtype.ext
    rw [C.actionN_val,h z.val,(C.mem_N z.val).mp z.2 a ha,zero_smul,Submodule.coe_zero]
  have ne : LinearMap.ker (C.actionN a z) ≠ ⊥ := by
    intro bot
    have g : (⟨x,hx⟩ : T.X a) ∈ LinearMap.ker (C.actionN a z) := e
    rw [bot,Submodule.mem_bot] at g
    exact nx (congrArg Subtype.val g)
  have := mt Submodule.finrank_eq_zero.mp ne
  have := mt (LinearMap.range_eq_bot.mp ∘ Submodule.finrank_eq_zero.mp) nz
  have d := (C.actionN a z).finrank_range_add_finrank_ker
  rw [show finrank k (T.X a) = 4 from full.2 a ha] at d
  obtain ⟨m,hm⟩ := C.even_action ha (C.actionN a z) (fun x => by
    rw [C.actionN_val,C.action_alt_big (by decide : 1 < 4) rank full ha z.val.2 x.2])
  omega

theorem product_vanish (ha : a ≠ 0) (z n : C.N)
    (comm : ∀ x, C.actionN a z (C.actionN a n x) = C.actionN a n (C.actionN a z x))
    (diag : ∀ x, C.B (C.actionN a z (C.actionN a n x)) x = 0) :
    ∀ x, C.actionN a z (C.actionN a n x) = 0 := by
  by_cases hn : C.actionN a n = 0
  · simp [hn]
  let D := (C.actionN a z).comp (C.actionN a n)
  let V := LinearMap.range (C.actionN a n)
  have dim : finrank k V = 2 := C.rank_two_action rank full ha n hn
  have strict : StrictFamily (fun _ : Unit => C.actionN a z) := by
    obtain ⟨S,hS,top,h⟩ := C.action_strict ha
    exact ⟨S,hS,top,fun i _ => h i z⟩
  have stable (i : Unit) : ∀ x ∈ V, C.actionN a z x ∈ V := by
    rintro _ ⟨x,rfl⟩; exact ⟨_,(comm x).symm⟩
  have ne : ¬ V ≤ ⊥ := fun h => by rw [bot_unique h,finrank_bot] at dim; omega
  obtain ⟨x,hx,nx,g⟩ := strict.step stable ne
  have pos : V ⊓ LinearMap.ker (C.actionN a z) ≠ ⊥ := by
    intro e
    have h : x ∈ V ⊓ LinearMap.ker (C.actionN a z) := ⟨hx,g ()⟩
    exact nx (e.le h)
  have := mt Submodule.finrank_eq_zero.mp pos
  have d := subspace_rank (C.actionN a z) V
  have eq : LinearMap.range D = V.map (C.actionN a z) := LinearMap.range_comp _ _
  rw [← eq] at d
  obtain ⟨m,hm⟩ := C.even_action ha D diag
  have e : D = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact fun y => DFunLike.congr_fun e y

theorem action_square_four (ha : a ≠ 0) (z : C.N) (x : T.X a) :
    C.actionN a z (C.actionN a z x) = 0 := by
  apply C.product_vanish rank full ha z z (fun _ => rfl) _ x
  intro y
  rw [C.action_sym ha]
  exact C.forms.alt a ha (C.actionN a z y)

theorem commute_four (ha : a ≠ 0) (z n : C.N) (x : T.X a) :
    C.actionN a z (C.actionN a n x) = C.actionN a n (C.actionN a z x) := by
  have h := C.action_square_four rank full ha (z+n) x
  simp only [map_add,LinearMap.add_apply,C.action_square_four rank full ha,zero_add,add_zero] at h
  symm
  exact (eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left
    (by rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]))

theorem N_comm_four (z n : C.N) : ⁅z.val.val,n.val.val⁆ = 0 := by
  have kill (i : Index 2) (hi : i ≠ 0) (v : L) (hv : v ∈ T.X i) : ⁅⁅z.val.val,n.val.val⁆,v⁆ = 0 := by
    have g := congrArg Subtype.val (C.commute_four rank full hi z n ⟨v,hv⟩)
    simp only [C.actionN_val] at g
    rw [twice_lie k z.val.val n.val.val,g,← two_smul k,
      show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  apply odd_faithful _ (T.two_generate (a := ![1,0]) (b := 1) (by decide) (by decide) (by decide))
  intro w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  rw [lie_add,kill _ (by decide) x hx,kill _ (by decide) y hy,add_zero]

theorem N_central_four (z : C.N) (t : T.H) : ⁅t.val,z.val.val⁆ = 0 := by
  obtain ⟨p,q,hp,hq,h⟩ := C.split
  let r := (C.rho t).1
  let s := (C.rho t).2
  have e := C.N_comm_four rank full ⟨_,(h t r s).mpr rfl⟩ z
  change ⁅t.val - (r • p.val + s • q.val),z.val.val⁆ = 0 at e
  rw [sub_lie,add_lie,smul_lie,smul_lie,← ad_apply (k := k) p.val,← ad_apply (k := k) q.val,
    hp,hq,z.val.2 0,z.val.2 1] at e
  simpa using e

theorem products_zero_small (ha : a ≠ 0) (z n : C.N) :
    ∀ x, C.actionN a z (C.actionN a n x) = 0 := by
  apply C.product_vanish rank full ha z n (C.commute_four rank full ha z n)
  intro x
  obtain ⟨t,ht⟩ := square_big (by decide : 1 < 4) rank full x.2
  rw [C.actionN_val,← C.pair_apply ha z.val.2 (C.actionN a n x).2 x.2,
    C.actionN_val,swap_lie k ⁅n.val.val,x.val⁆,swap_lie k n.val.val,← ht,
    C.N_central_four rank full,map_zero]

theorem rank_image_four (ha : a ≠ 0) : finrank k (LinearMap.range (C.actionN a)) ≤ 1 := by
  by_cases h : C.actionN a = 0
  · rw [LinearMap.range_eq_bot.mpr h,finrank_bot]; decide
  obtain ⟨z,hz⟩ : ∃ z, C.actionN a z ≠ 0 := not_forall.mp (fun g => h (LinearMap.ext g))
  let S := LinearMap.ker (C.actionN a z)
  have dim : finrank k S = 2 := by
    have g := (C.actionN a z).finrank_range_add_finrank_ker
    rw [C.rank_two_action rank full ha z hz,show finrank k (T.X a) = 4 from full.2 a ha] at g
    unfold S; omega
  let R := LinearMap.range (C.actionN a)
  have sym (t : R) (x y : T.X a) : C.B (t.val x) y = C.B (t.val y) x := by
    obtain ⟨n,e⟩ := t.2
    rw [← e,C.action_sym ha]
  have diag (t : R) (x : T.X a) : C.B (t.val x) x = 0 := by
    obtain ⟨n,e⟩ := t.2
    rw [← e,C.actionN_val,C.action_alt_big (by decide : 1 < 4) rank full ha n.val.2 x.2]
  have into (t : R) (x : T.X a) : t.val x ∈ S := by
    obtain ⟨n,e⟩ := t.2
    rw [← e]; exact C.products_zero_small rank full ha z n x
  have g := Image.bound (W := ↥R) (V := ↥(T.X a)) (k := k) R.subtype (fun t h => Subtype.ext (LinearMap.ext h))
    (C.forms.nd a ha) (C.forms.alt _ ha) (fun t x y => sym t x y) (fun t x => diag t x) S (fun t x => into t x)
  rw [dim] at g
  exact g.trans (by decide)

theorem orbit_four (ha : a ≠ 0) (x : T.X a) : finrank k (C.orbit x) ≤ 1 := by
  let f : End k (T.X a) →ₗ[k] T.X a := LinearMap.applyₗ x
  have eq : C.orbit x = (LinearMap.range (C.actionN a)).map f :=
    LinearMap.range_comp (C.actionN a) f
  rw [eq]
  exact (Submodule.finrank_map_le _ _).trans (C.rank_image_four rank full ha)

theorem K_kills_four (ha : a ≠ 0) (x y : T.X a) : C.actionN a (C.K ha x y) x = 0 := by
  let D := ((C.actionN a).flip x).comp (C.Kmap ha x)
  have diag (u : T.X a) : C.B (D u) u = 0 := by
    obtain ⟨t,ht⟩ := square_big (by decide : 1 < 4) rank full x.2
    change C.B (C.actionN a (C.K ha x u) x) u = 0
    rw [C.actionN_val]
    change C.B ⁅⁅x.val,u.val⁆ - C.B x u • (C.axis ha).val,x.val⁆ u = 0
    rw [sub_lie,smul_lie,C.axis_act ha x.2,ite_eq_left (Or.inr rfl),smul_zero,sub_zero,
      swap_lie k ⁅x.val,u.val⁆,← ht,C.action_alt_big (by decide : 1 < 4) rank full ha t.2 u.2]
  obtain ⟨m,hm⟩ := C.even_action ha D diag
  have le : LinearMap.range D ≤ C.orbit x := LinearMap.range_comp_le_range _ _
  have := (Submodule.finrank_mono le).trans (C.orbit_four rank full ha x)
  have e : D = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact DFunLike.congr_fun e y

include C
theorem bracket_repeat_four (ha : a ≠ 0) (x y : T.X a) : ⁅⁅x.val,y.val⁆,x.val⁆ = 0 := by
  have h := congrArg Subtype.val (C.K_kills_four rank full ha x y)
  rw [C.actionN_val,Submodule.coe_zero] at h
  change ⁅⁅x.val,y.val⁆ - C.B x y • (C.axis ha).val,x.val⁆ = 0 at h
  rw [sub_lie,smul_lie,C.axis_act ha x.2,ite_eq_left (Or.inr rfl),smul_zero,sub_zero] at h
  exact h

theorem J_kills_four (ha : a ≠ 0) (x y u : T.X a) : ⁅⁅x.val,y.val⁆,u.val⁆ = 0 := by
  have h := C.bracket_repeat_four rank full ha (x+y) u
  rw [Submodule.coe_add,add_lie,add_lie,lie_add,lie_add,C.bracket_repeat_four rank full ha x u,
    C.bracket_repeat_four rank full ha y u,zero_add,add_zero,swap_lie k ⁅x.val,u.val⁆,
    swap_lie k ⁅y.val,u.val⁆,add_comm] at h
  rw [twice_lie k x.val y.val]; exact h

theorem K_kills_all_four (ha : a ≠ 0) (x y u : T.X a) : C.actionN a (C.K ha x y) u = 0 := by
  apply Subtype.ext
  rw [C.actionN_val,Submodule.coe_zero]
  change ⁅⁅x.val,y.val⁆ - C.B x y • (C.axis ha).val,u.val⁆ = 0
  rw [sub_lie,smul_lie,C.axis_act ha u.2,ite_eq_left (Or.inr rfl),smul_zero,sub_zero,
    C.J_kills_four rank full ha]

end LieCharTwo.Frame.Characters
