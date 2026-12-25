import LieCharTwo.BoundEight

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- Restricted square with values in H, characterized by its adjoint action. -/
noncomputable def sqH (rank : HasRank k L 2) (full : T.Full 8) (x : T.X a) : T.H :=
  (square_H rank full x.2).choose

variable (rank : HasRank k L 2) (full : T.Full 8)

theorem sqH_act (x : T.X a) (v : L) : ⁅(sqH rank full x).val,v⁆ = ⁅x.val,⁅x.val,v⁆⁆ :=
  (square_H rank full x.2).choose_spec v

theorem sqH_add (x y : T.X a) : (sqH rank full (x+y)).val =
    (sqH rank full x).val + (sqH rank full y).val + ⁅x.val,y.val⁆ := by
  apply simple_ad_injective (k := k)
  ext v
  rw [ad_apply,ad_apply,sqH_act,add_lie,add_lie,sqH_act,sqH_act,twice_lie k]
  simp only [Submodule.coe_add,add_lie,lie_add]
  abel

theorem sqH_smul (x : T.X a) (r : k) : sqH rank full (r • x) = r^2 • sqH rank full x := by
  apply Subtype.ext
  apply simple_ad_injective (k := k)
  ext v
  rw [ad_apply,ad_apply,sqH_act,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    smul_lie,smul_lie,lie_smul,smul_lie,sqH_act,smul_smul,pow_two]

theorem sqH_own (ha : a ≠ 0) (x : T.X a) : C.r a (sqH rank full x) = 0 := by
  by_cases hx : x.val = 0
  · have h : (sqH rank full x).val = 0 := by
      apply simple_ad_injective (k := k)
      ext v
      rw [ad_apply,ad_apply,sqH_act,hx,zero_lie,zero_lie]
    rw [h,map_zero]
  apply C.unique ha _ x.2 hx
  rw [sqH_act,lie_self,lie_zero,zero_smul]

noncomputable def q (b : Index 2) (x : T.X a) := C.r b (sqH rank full x)

theorem q_add (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x y : T.X a) :
    C.q rank full b (x+y) = C.q rank full b x + C.q rank full b y + C.B x y := by
  unfold q
  rw [sqH_add,map_add,map_add,C.eval hb ha ab.symm _ x.2 _ y.2]

theorem q_smul (x : T.X a) (r : k) : C.q rank full b (r • x) = r^2 * C.q rank full b x := by
  unfold q
  rw [sqH_smul,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul]

noncomputable def eta (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x : T.X a) : C.N :=
  ⟨_,C.axis_sub ha hb ab _ (C.sqH_own rank full ha x)⟩

theorem eta_add (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x y : T.X a) :
    C.eta rank full ha hb ab (x+y) = C.eta rank full ha hb ab x + C.eta rank full ha hb ab y + C.K ha x y := by
  apply Subtype.ext
  apply Subtype.ext
  let t := (C.axis ha).val
  change (sqH rank full (x+y)).val - C.q rank full b (x+y) • t =
    (sqH rank full x).val - C.q rank full b x • t + ((sqH rank full y).val - C.q rank full b y • t) +
      (⁅x.val,y.val⁆ - C.B x y • t)
  rw [sqH_add,C.q_add rank full ha hb ab,add_smul,add_smul]
  abel

omit [IsAlgClosed k] in
theorem K_comm (ha : a ≠ 0) (x y : T.X a) : C.K ha x y = C.K ha y x := by
  apply Subtype.ext
  apply Subtype.ext
  change ⁅x.val,y.val⁆ - C.B x y • (C.axis ha).val = ⁅y.val,x.val⁆ - C.B y x • (C.axis ha).val
  rw [swap_lie k,C.sym]

/-- Note 24, identity (1). -/
theorem eta_act (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x v : T.X a) :
    C.actionN a (C.eta rank full ha hb ab x) v = C.actionN a (C.K ha v x) x := by
  apply Subtype.ext
  rw [C.actionN_val,C.actionN_val,C.K_comm ha v x]
  change ⁅(sqH rank full x).val - C.q rank full b x • (C.axis ha).val,v.val⁆ =
    ⁅⁅x.val,v.val⁆ - C.B x v • (C.axis ha).val,x.val⁆
  rw [sub_lie,sub_lie,smul_lie,smul_lie,C.axis_act ha v.2,C.axis_act ha x.2,
    ite_eq_left (Or.inr rfl),smul_zero,sub_zero,ite_eq_left (Or.inr rfl),
    smul_zero,sub_zero,sqH_act,swap_lie k x.val ⁅x.val,v.val⁆]

theorem eta_kills (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x : T.X a) :
    C.actionN a (C.eta rank full ha hb ab x) x = 0 := by
  apply Subtype.ext
  rw [C.actionN_val]
  change ⁅(sqH rank full x).val - C.q rank full b x • (C.axis ha).val,x.val⁆ = 0
  rw [sub_lie,smul_lie,C.axis_act ha x.2,ite_eq_left (Or.inr rfl),smul_zero,sub_zero,sqH_act,lie_self,lie_zero]

theorem eta_nonzero (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (hn : C.N ≠ ⊥) :
    ∃ x : T.X a, C.eta rank full ha hb ab x ≠ 0 := by
  by_contra! h
  have le : Submodule.span k {z : C.N | ∃ x y, C.K ha x y = z} ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro u ⟨x,y,rfl⟩
    have e := C.eta_add rank full ha hb ab x y
    rw [h,h,h,zero_add,zero_add] at e
    exact e.symm
  rw [C.K_span rank full ha] at le
  apply hn
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have m : (⟨z,hz⟩ : C.N) ∈ (⊥ : Submodule k C.N) := le (Submodule.mem_top : (⟨z,hz⟩ : C.N) ∈ _)
  exact congrArg Subtype.val (show (⟨z,hz⟩ : C.N) = 0 from m)

/-- A nonzero square residual produces a strict chain
0 < kη(x) < η(x)ᗮ < N. This avoids a separate dependence lemma for two operators. -/
theorem N_ge_four (hr : HasRank k L 2) (hf : T.Full 8) (hn : C.N ≠ ⊥) : 4 ≤ finrank k C.N := by
  let p : Index 2 := ![1,0]
  let q : Index 2 := ![0,1]
  have hp : p ≠ 0 := by decide
  have hq : q ≠ 0 := by decide
  have pq : p ≠ q := by decide
  obtain ⟨x,nx⟩ := C.eta_nonzero hr hf hp hq pq hn
  let e := C.eta hr hf hp hq pq x
  have kill : C.actionN p e x = 0 := C.eta_kills hr hf hp hq pq x
  have ex : ∃ v, C.actionN p e v ≠ 0 := by
    by_contra! h
    apply nx
    apply Subtype.ext
    apply C.faithful hr hf hp e.2
    intro v hv
    exact (C.actionN_val e ⟨v,hv⟩).symm.trans (congrArg Subtype.val (h ⟨v,hv⟩))
  obtain ⟨v,hv⟩ := ex
  let S := Submodule.span k {e}
  let U := LinearMap.ker (C.P e)
  have l : (⊥ : Submodule k C.N) < S := by
    apply lt_of_le_not_ge bot_le
    exact fun h => nx (h (Submodule.subset_span (by simp : e ∈ ({e} : Set C.N))))
  have m : S < U := by
    refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) ?_
    · rintro _ (rfl : _ = e)
      exact C.P_alt hr hf _
    intro h
    have kx : C.K hp x v ∈ U := by
      change C.P e (C.K hp x v) = 0
      rw [C.P_K hr hf hp,← C.actionN_val e x,kill]
      simp
    obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp (h kx)
    apply hv
    unfold e
    rw [C.eta_act hr hf hp hq pq,C.K_comm hp v x,← er,map_smul,LinearMap.smul_apply,kill,smul_zero]
  have u : U < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro h
    exact nx ((C.P_nd hr hf).1 e fun y => h (Submodule.mem_top : y ∈ _))
  have L := Submodule.finrank_lt_finrank_of_lt l
  have M := Submodule.finrank_lt_finrank_of_lt m
  have H := Submodule.finrank_lt_finrank_of_lt u
  rw [finrank_bot] at L
  rw [finrank_top] at H
  obtain ⟨n,h⟩ := C.N_even hr hf
  omega

theorem dimensions_without_28 (hr : HasRank k L 2) (hf : T.Full 8) :
    finrank k L ∈ ({26,30,32,34,36,38} : Finset ℕ) := by
  obtain ⟨D,hd,_⟩ := note23_one hr hf
  by_cases hn : D.N = ⊥
  · rw [hn,finrank_bot,add_zero] at hd
    simp [hd]
  have low := D.N_ge_four hr hf hn
  have range := D.N_range hr hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at range ⊢
  omega

end LieCharTwo.Frame.Characters
