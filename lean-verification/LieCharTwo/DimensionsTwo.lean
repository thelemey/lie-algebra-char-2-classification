import LieCharTwo.ActionsFour
import LieCharTwo.Extreme

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

variable (rank : HasRank k L 2) (full : T.Full 4)
include rank full

theorem kernel_four (ha : a ≠ 0) {z : C.N} (nz : C.actionN a z ≠ 0)
    {v : L} (hv : v ∈ T.X a) (kill : ⁅z.val.val,v⁆ = 0) (n : C.N) : ⁅n.val.val,v⁆ = 0 := by
  let D := C.actionN a z
  have sub : LinearMap.range D ≤ LinearMap.ker D := by
    rintro _ ⟨x,rfl⟩; exact C.action_square_four rank full ha z x
  have eq : LinearMap.range D = LinearMap.ker D := by
    have := D.finrank_range_add_finrank_ker
    have d : finrank k (LinearMap.range D) = 2 := C.rank_two_action rank full ha z nz
    have e : finrank k (T.X a) = 4 := full.2 a ha
    exact Submodule.eq_of_le_of_finrank_le sub (by omega)
  have m : (⟨v,hv⟩ : T.X a) ∈ LinearMap.range D := by
    rw [eq,LinearMap.mem_ker]
    apply Subtype.ext
    unfold D; rw [C.actionN_val,Submodule.coe_zero]; exact kill
  obtain ⟨x,hx⟩ := m
  have h : C.actionN a n ⟨v,hv⟩ = 0 := hx ▸ C.products_zero_small rank full ha n z x
  simpa only [C.actionN_val,Submodule.coe_zero] using congrArg Subtype.val h

omit rank full [IsAlgClosed k] [FiniteDimensional k L] in
theorem active_neighbor (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) {z : C.N} (nz : z ≠ 0)
    (kill : ∀ x ∈ T.X a, ⁅z.val.val,x⁆ = 0) : C.actionN b z ≠ 0 := by
  intro e
  apply nz
  apply Subtype.ext; apply Subtype.ext
  apply odd_faithful _ (T.two_generate ha hb ab)
  intro w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  rw [lie_add,kill x hx,zero_add]
  have h := C.actionN_val z (⟨y,hy⟩ : T.X b)
  rw [e,LinearMap.zero_apply,Submodule.coe_zero] at h
  exact h.symm

theorem kill_neighbor_four (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) {z : C.N} (nz : z ≠ 0)
    (kill : ∀ x ∈ T.X a, ⁅z.val.val,x⁆ = 0) {v : L} (hv : v ∈ T.X b) (h : ⁅z.val.val,v⁆ = 0)
    (n : C.N) (x : T.X a) : ⁅⁅n.val.val,x.val⁆,v⁆ = 0 := by
  have hc : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) a b ab
  have g : ⁅z.val.val,⁅x.val,v⁆⁆ = 0 := by
    rw [leibniz_lie,kill x x.2,h,zero_lie,lie_zero,add_zero]
  rw [twice_lie k n.val.val x.val,
    C.kernel_four rank full hc (C.active_neighbor ha hc (by simpa using hb) nz kill)
      (T.bracket_mem x.2 hv) g n,
    C.kernel_four rank full hb (C.active_neighbor ha hb ab nz kill) hv h n,lie_zero,zero_add]

/-- If one nonzero element of N kills a root space, they all do. -/
theorem kernel_dichotomy (ha : a ≠ 0) {z : C.N} (nz : z ≠ 0)
    (kill : ∀ x ∈ T.X a, ⁅z.val.val,x⁆ = 0) (n : C.N) (x : T.X a) : C.actionN a n x = 0 := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  have hc : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) a b ab
  obtain ⟨v,hv,nv,g⟩ := C.common hb
  have h : ⁅z.val.val,v⁆ = 0 := by rw [g z.val,(C.mem_N z.val).mp z.2 b hb,zero_smul]
  apply (C.forms.nd a ha).1
  intro y
  have gy : ⁅z.val.val,⁅y.val,v⁆⁆ = 0 := by rw [leibniz_lie,kill y y.2,h,zero_lie,lie_zero,add_zero]
  have t := g ⟨_,T.same_mem_H (C.actionN a n x).2 y.2⟩
  simp only [C.eval hb ha ab.symm _ (C.actionN a n x).2 _ y.2] at t
  rw [C.actionN_val,twice_lie k ⁅n.val.val,x.val⁆ y.val,
    C.kill_neighbor_four rank full ha hc (by simpa using hb) nz kill (T.bracket_mem y.2 hv) gy n x,
    C.kill_neighbor_four rank full ha hb ab nz kill hv h n x,lie_zero,zero_add] at t
  change C.B (C.actionN a n x) y = 0
  rw [C.actionN_val]; exact (smul_eq_zero.mp t.symm).resolve_right nv

theorem small_J_four (ha : a ≠ 0) {z : C.N} (act : C.actionN a z ≠ 0) :
    finrank k (T.J a) ≤ 1 := by
  have le : T.J a ≤ Submodule.span k {(C.axis ha).val} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let u : T.X a := ⟨x,hx⟩
    let v : T.X a := ⟨y,hy⟩
    have e : C.K ha u v = 0 := by
      by_contra ne
      apply act
      apply LinearMap.ext
      intro w
      apply C.kernel_dichotomy rank full ha ne _ z w
      intro r hr
      have g := congrArg Subtype.val (C.K_kills_all_four rank full ha u v ⟨r,hr⟩)
      rw [C.actionN_val,Submodule.coe_zero] at g
      exact g
    have g := congrArg (fun t : C.N => t.val.val) e
    change ⁅x,y⁆ - C.B x y • (C.axis ha).val = 0 at g
    exact Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp g).symm⟩
  exact (Submodule.finrank_mono le).trans (by simpa using finrank_span_le_card (R := k) ({(C.axis ha).val} : Set L))

omit rank full [IsAlgClosed k] in
theorem H_dim : finrank k T.H = 2 + finrank k C.N := by
  have d := C.rho.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr C.rho_onto,finrank_top,finrank_prod,finrank_self] at d
  exact d.symm

theorem N_bot_four : C.N = ⊥ := by
  by_contra hn
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let n : C.N := ⟨z,hz⟩
  have ne : n ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have other {i j : Index 2} (hi : i ≠ 0) (hj : j ≠ 0) (ij : i ≠ j) (h : C.actionN i n = 0) :
      C.actionN j n ≠ 0 := by
    apply C.active_neighbor hi hj ij ne
    intro x hx
    have g := C.actionN_val n (⟨x,hx⟩ : T.X i)
    rw [h,LinearMap.zero_apply,Submodule.coe_zero] at g
    exact g.symm
  have bad {i j : Index 2} (hi : i ≠ 0) (hj : j ≠ 0) (ij : i ≠ j)
      (u : C.actionN i n ≠ 0) (v : C.actionN j n ≠ 0) : False := by
    have := C.small_J_four rank full hi u
    have := C.small_J_four rank full hj v
    have := Submodule.finrank_mono (T.split_H hi hj ij)
    have := Submodule.finrank_sup_add_finrank_inf_eq (T.J i) (T.J j)
    have := C.H_dim
    have := mt Submodule.finrank_eq_zero.mp hn
    omega
  let i : Index 2 := ![1,0]
  let j : Index 2 := ![0,1]
  have hi : i ≠ 0 := by decide
  have hj : j ≠ 0 := by decide
  have k1 : (1 : Index 2) ≠ 0 := by decide
  by_cases u : C.actionN i n = 0
  · exact bad hj k1 (by decide) (other hi hj (by decide) u) (other hi k1 (by decide) u)
  by_cases v : C.actionN j n = 0
  · exact bad hi k1 (by decide) u (other hj k1 (by decide) v)
  exact bad hi hj (by decide) u v

omit rank full [IsAlgClosed k] in
theorem N_bot_two (h : T.Full 2) : C.N = ⊥ := by
  have d := dim_zero_bound h
  rw [show Fintype.card {p : Fin 2 × Fin 2 // p.1 < p.2} = 1 by decide] at d
  have := C.H_dim
  exact Submodule.finrank_eq_zero.mp (by omega)

omit full in
theorem N_bot_big {d : ℕ} (h : T.Full d) (big : 1 < d) : C.N = ⊥ := by
  obtain ⟨m,hm,hm'⟩ := (T.note22 rank).2.1
  have e := (hm'.2 1 one_ne_zero).symm.trans (h.2 1 one_ne_zero)
  subst m
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · omega
  · exact C.N_bot_two h
  · exact C.N_bot_four rank h
  · exact C.N_bot rank h

omit full in
theorem regular_big {d : ℕ} (h : T.Full d) (big : 1 < d) :
    finrank k L = 2 + 3*d ∧ finrank k T.H = 2 ∧
    ∃ B : T.Characters, B.N = ⊥ ∧ ∃ p q : T.H, ad k L p = T.op 0 ∧ ad k L q = T.op 1 ∧
      ∀ z : T.H, ∃ x y : k, z = x • p + y • q := by
  have act := (T.active_iff_restricted rank).mpr ((T.restricted_iff_big rank h).mpr big)
  obtain ⟨B⟩ := characters_of_sections rank (T.singular_sections rank) act
  have bot := B.N_bot_big rank h big
  have dim := B.H_dim
  rw [bot,finrank_bot,add_zero] at dim
  have e := T.dim_full h
  norm_num at e
  obtain ⟨p,q,hp,hq,split⟩ := B.split
  refine ⟨by omega,dim,B,bot,p,q,hp,hq,?_⟩
  intro z
  have m := (split z (B.rho z).1 (B.rho z).2).mpr rfl
  rw [bot,Submodule.mem_bot,sub_eq_zero] at m
  exact ⟨_,_,m⟩

omit full in
theorem dimensions_two (T : Frame k L 2) :
    (T.Full 1 ∧ finrank k T.H = 0 ∧ finrank k L = 3) ∨
    (T.Full 2 ∧ finrank k T.H = 2 ∧ finrank k L = 8) ∨
    (T.Full 4 ∧ finrank k T.H = 2 ∧ finrank k L = 14) ∨
    (T.Full 8 ∧ finrank k T.H = 2 ∧ finrank k L = 26) := by
  obtain ⟨d,hd,h⟩ := (T.note22 rank).2.1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have e := (T.one_iff_three rank).mp h
    exact .inl ⟨h,Submodule.finrank_eq_zero.mpr ((T.zero_iff_three rank).mpr e),e⟩
  · obtain ⟨e,g,_⟩ := regular_big rank h (by decide)
    exact .inr (.inl ⟨h,g,e⟩)
  · obtain ⟨e,g,_⟩ := regular_big rank h (by decide)
    exact .inr (.inr (.inl ⟨h,g,e⟩))
  · obtain ⟨e,g,_⟩ := regular_big rank h (by decide)
    exact .inr (.inr (.inr ⟨h,g,e⟩))

omit full in
/-- The final dimension bound strengthens the aggregate list in Note 23 §4. -/
theorem rank_two_dimensions : finrank k L ∈ ({3,8,14,26} : Finset ℕ) := by
  obtain ⟨S⟩ := rank.1
  have := dimensions_two rank S
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

omit full in
theorem same_multiplicity (S T : Frame k L 2) {d : ℕ} (h : S.Full d) : T.Full d := by
  obtain ⟨e,he⟩ := T.rank_two_full rank
  suffices d = e by rwa [this]
  by_cases hd : d = 1
  · subst d
    exact ((T.one_iff_three rank).mpr ((S.one_iff_three rank).mp h)).2 1 one_ne_zero |>.symm.trans
      (he.2 1 one_ne_zero)
  by_cases he1 : e = 1
  · subst e
    exact (h.2 1 one_ne_zero).symm.trans
      (((S.one_iff_three rank).mpr ((T.one_iff_three rank).mp he)).2 1 one_ne_zero)
  have := h.1
  have := he.1
  have := (regular_big rank h (by omega)).1
  have := (regular_big rank he (by omega)).1
  omega

end LieCharTwo.Frame.Characters
