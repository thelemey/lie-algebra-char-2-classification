import LieCharTwo.Note24

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

variable (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥)
include rank full hn

theorem central_kill (hb : b ≠ 0) {z : C.N} (hz : z ∈ C.centralN) (n : C.N) {v : L}
    (hv : v ∈ T.X b) : ⁅z.val.val,⁅n.val.val,v⁆⁆ = 0 := by
  simpa only [C.actionN_val,Submodule.coe_zero] using
    congrArg Subtype.val (C.central_products_zero rank full hn hb hz n ⟨v,hv⟩)

/-- The first commutator of the zero product with ad x for x in ker z. -/
theorem central_first (hb : b ≠ 0) (ab : a ≠ b) {z : C.N} (hz : z ∈ C.centralN)
    {x : T.X a} (hx : C.actionN a z x = 0) (n : C.N) {v : L} (hv : v ∈ T.X b) :
    ⁅z.val.val,⁅(C.actionN a n x).val,v⁆⁆ = 0 := by
  have hc : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) a b ab
  have h := C.central_kill rank full hn hc hz n (T.bracket_mem x.2 hv)
  have e : ⁅z.val.val,x.val⁆ = 0 := by
    simpa only [C.actionN_val,Submodule.coe_zero] using congrArg Subtype.val hx
  rw [leibniz_lie n.val.val x.val,lie_add,leibniz_lie z.val.val x.val,e,zero_lie,
    C.central_kill rank full hn hb hz n hv,lie_zero,add_zero,add_zero] at h
  rw [C.actionN_val]; exact h

/-- Commuting again with ad y eliminates the mixed product. Faithfulness on
one neighbour then forces every alternating action to vanish on ker z × ker z. -/
theorem central_second (ha : a ≠ 0) {z : C.N} (hz : z ∈ C.centralN) (nz : z ≠ 0)
    {x y : T.X a} (hx : C.actionN a z x = 0) (hy : C.actionN a z y = 0) (n : C.N) :
    C.B (C.actionN a n x) y = 0 := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  have hc : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) a b ab
  have ac : a ≠ a+b := by simpa using hb
  let u := C.actionN a n x
  have e : ⁅z.val.val,y.val⁆ = 0 := by
    simpa only [C.actionN_val,Submodule.coe_zero] using congrArg Subtype.val hy
  by_contra ne
  apply nz
  apply C.action_faith rank full hb
  intro v
  have h : ⁅z.val.val,⁅⁅u.val,y.val⁆,v.val⁆⁆ = 0 := by
    rw [twice_lie k u.val y.val,lie_add,leibniz_lie z.val.val y.val,e,zero_lie,
      C.central_first rank full hn hc ac hz hx n (T.bracket_mem y.2 v.2),
      C.central_first rank full hn hb ab hz hx n v.2,lie_zero,add_zero,add_zero]
  have t := C.central_kill rank full hn hb hz (C.K ha u y) v.2
  change ⁅z.val.val,⁅⁅u.val,y.val⁆ - C.B u y • (C.axis ha).val,v.val⁆⁆ = 0 at t
  rw [sub_lie,smul_lie,C.axis_act ha v.2,ite_eq_right (not_or.mpr ⟨hb,ab.symm⟩),lie_sub,
    lie_smul,h,sub_eq_zero,eq_comm] at t
  apply Subtype.ext
  rw [C.actionN_val,Submodule.coe_zero]
  exact (smul_eq_zero.mp t).resolve_left ne

theorem orbit_le_central (ha : a ≠ 0) {z : C.N} (hz : z ∈ C.centralN) (nz : z ≠ 0)
    {x : T.X a} (hx : C.actionN a z x = 0) : C.orbit x ≤ LinearMap.range (C.actionN a z) := by
  rw [C.orbit_le]
  intro n
  rw [← LinearMap.BilinForm.orthogonal_orthogonal (C.forms.nd a ha) (C.forms.alt _ ha).isRefl
    (LinearMap.range (C.actionN a z))]
  intro y hy
  have ey : C.actionN a z y = 0 := by
    apply (C.forms.nd a ha).1
    intro v
    change C.B (C.actionN a z y) v = 0
    rw [C.action_sym ha]
    exact hy _ ⟨v,rfl⟩
  change C.B y (C.actionN a n x) = 0
  rw [C.sym]; exact C.central_second rank full hn ha hz nz hx ey n

omit hn in
theorem action_even (ha : a ≠ 0) (z : C.N) : Even (finrank k (LinearMap.range (C.actionN a z))) := by
  let D := C.actionN a z
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl (LinearMap.ker D)
  have dim : finrank k (LinearMap.range D) = finrank k Y := by
    have := Submodule.finrank_add_eq_of_isCompl hY
    have := D.finrank_range_add_finrank_ker
    omega
  let F : LinearMap.BilinForm k Y := ((C.B.restrict (T.X a)).comp D LinearMap.id).restrict Y
  have alt : F.IsAlt := by
    intro x
    change C.B (C.actionN a z x.val) x.val = 0
    rw [C.actionN_val,C.action_alt rank full ha z.val.2 x.val.2]
  have nondeg (x : Y) (hx : ∀ y, F x y = 0) : x = 0 := by
    apply Subtype.ext
    apply (Submodule.disjoint_def.mp hY.disjoint) _ _ x.2
    apply LinearMap.mem_ker.mpr
    apply (C.forms.nd a ha).1
    intro y
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp
      (by rw [hY.sup_eq_top]; trivial : y ∈ LinearMap.ker D ⊔ Y)
    have e : C.actionN a z u = 0 := hu
    change C.B (C.actionN a z x.val) (u+w) = 0
    rw [map_add,C.action_sym ha z x.val u,e,Submodule.coe_zero,map_zero,LinearMap.zero_apply,zero_add]
    exact hx ⟨w,hw⟩
  have nd : F.Nondegenerate := ⟨nondeg,fun x hx => nondeg x fun y => alt.isRefl _ _ (hx y)⟩
  have h : StrictFamily (fun _ : Unit => (0 : End k Y)) := by
    refine ⟨fun n => if n = 0 then ⊥ else ⊤,by simp,⟨1,by simp⟩,?_⟩
    intros; exact Submodule.zero_mem _
  rw [dim]; exact h.even alt nd (by intros; simp)

/-- All the nonzero elements of such a space have the same two-dimensional
image. There is only one alternating coordinate on that plane. -/
theorem common_image_bound (ha : a ≠ 0) {x : T.X a} (nx : x ∉ C.U a) (Z : Submodule k C.N)
    (cent : Z ≤ C.centralN) (kill : ∀ z ∈ Z, C.actionN a z x = 0)
    (small : ∀ z ∈ Z, finrank k (LinearMap.range (C.actionN a z)) ≤ 3) (pos : Z ≠ ⊥) :
    finrank k (C.orbit x) = 2 ∧ finrank k Z ≤ 1 := by
  have low := C.orbit_ge_two rank full ha nx
  have eq (z : C.N) (hz : z ∈ Z) (nz : z ≠ 0) :
      finrank k (C.orbit x) = 2 ∧ C.orbit x = LinearMap.range (C.actionN a z) := by
    have sub := C.orbit_le_central rank full hn ha (cent hz) nz (kill z hz)
    have := Submodule.finrank_mono sub
    obtain ⟨m,hm⟩ := C.action_even rank full ha z
    have := small z hz
    exact ⟨by omega,Submodule.eq_of_le_of_finrank_le sub (by omega)⟩
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pos
  have dim := (eq z hz nz).1
  have le : Z ≤ C.intoN (C.orbit x) := by
    intro t ht y
    by_cases nt : t = 0
    · simp [nt]
    rw [(eq t ht nt).2]
    exact ⟨y,rfl⟩
  have := (Submodule.finrank_mono le).trans (C.intoN_dim rank full ha (C.orbit x))
  rw [dim] at this
  exact ⟨dim,this.trans (by decide)⟩

theorem exclude_three (ha : a ≠ 0) (three : finrank k (C.U a) = 3) : False := by
  have ne : ¬ C.perp a ≤ C.U a := by
    intro h
    have := Submodule.finrank_mono h
    have := C.perp_dim full ha three
    omega
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp ne
  have le : C.centralN ≤ C.intoN (C.U a) := (C.central_eq rank full hn ha three).le
  have dz := (C.three_dims rank full hn ha three).2.1
  have d := C.common_image_bound rank full hn ha nx C.centralN le_rfl
    (fun z hz => (C.into_U_iff ha z).mp (le hz) x hx)
    (fun z hz => (Submodule.finrank_mono (show LinearMap.range (C.actionN a z) ≤ C.U a by
      rintro _ ⟨y,rfl⟩; exact le hz y)).trans three.le) (by intro h; rw [h,finrank_bot] at dz; omega)
  omega

theorem exclude_four (ha : a ≠ 0) (four : finrank k (C.U a) = 4) : False := by
  obtain ⟨x,nx,_⟩ := C.second_vector rank full hn ha
  have into (z : C.N) (y : T.X a) : C.actionN a z y ∈ C.U a :=
    (C.mem_U _).mpr fun n => C.products_zero_four rank full hn ha four n z y
  let S := C.U a ⊓ LinearMap.ker ((C.B.restrict (T.X a)).flip x)
  have lt : S < C.U a := by
    refine lt_of_le_not_ge inf_le_left fun sub => nx ((C.mem_U _).mpr ?_)
    intro z
    apply (C.forms.nd a ha).1
    intro y
    change C.B (C.actionN a z x) y = 0
    rw [C.action_sym ha]
    exact (sub (into z y)).2
  have small : finrank k S ≤ 3 := by
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega
  let Z := LinearMap.ker ((C.actionN a).flip x)
  have d : finrank k (C.orbit x) + finrank k Z = finrank k C.N :=
    ((C.actionN a).flip x).finrank_range_add_finrank_ker
  have sub : C.orbit x ≤ S := by
    rw [C.orbit_le]
    intro z
    refine ⟨into z x,?_⟩
    change C.B (C.actionN a z x) x = 0
    rw [C.actionN_val,C.action_alt rank full ha z.val.2 x.2]
  have low := C.N_ge_four rank full hn
  have := Submodule.finrank_mono sub
  have pos : Z ≠ ⊥ := by intro e; rw [e,finrank_bot] at d; omega
  have cent : Z ≤ C.centralN := by
    intro z _
    apply (C.central_iff _).mpr
    intro n
    apply C.action_faith rank full ha
    intro y
    rw [C.action_comm,C.products_zero_four rank full hn ha four,
      C.products_zero_four rank full hn ha four,add_zero]
  have le (z : C.N) (hz : z ∈ Z) : LinearMap.range (C.actionN a z) ≤ S := by
    rintro _ ⟨y,rfl⟩
    refine ⟨into z y,?_⟩
    have e : C.actionN a z x = 0 := hz
    change C.B (C.actionN a z y) x = 0
    rw [C.action_sym ha,e]; simp
  have := C.common_image_bound rank full hn ha nx Z cent (fun _ hz => hz)
    (fun z hz => (Submodule.finrank_mono (le z hz)).trans small) pos
  omega

omit hn in
theorem N_bot : C.N = ⊥ := by
  by_contra h
  have ha : (![1,0] : Index 2) ≠ 0 := by decide
  exact (C.U_dim rank full h ha).elim (C.exclude_three rank full h ha) (C.exclude_four rank full h ha)

omit hn in
/-- Note 25. The whole zero space consists of the two toral directions. -/
theorem note25 : finrank k L = 26 ∧ finrank k T.H = 2 ∧
    ∃ p q : T.H, ad k L p = T.op 0 ∧ ad k L q = T.op 1 ∧
      ∀ z : T.H, ∃ x y : k, z = x • p + y • q := by
  obtain ⟨B,h,_⟩ := note23_one rank full
  rw [B.N_bot rank full,finrank_bot,add_zero] at h
  have d := T.dim_full full
  obtain ⟨p,q,hp,hq,split⟩ := B.split
  refine ⟨h,by norm_num at d; omega,p,q,hp,hq,?_⟩
  intro z
  have m := (split z (B.rho z).1 (B.rho z).2).mpr rfl
  rw [B.N_bot rank full,Submodule.mem_bot,sub_eq_zero] at m
  exact ⟨_,_,m⟩

end LieCharTwo.Frame.Characters
