import LieCharTwo.Note23

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L]

/-- Descent along the bracket. We work on H before restricting to N. -/
def Represents (a : Index 2) (z : L) (f : Module.Dual k L) : Prop :=
  ∀ x ∈ T.X a, ∀ y ∈ T.X a, f ⁅x,y⁆ = C.B ⁅z,x⁆ y

omit [FiniteDimensional k L] in
theorem represents_J (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) {z : L} (hz : z ∈ T.J b) :
    ∃ f, C.Represents a z f := by
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v,hv,w,hw,rfl⟩ := hu
    refine ⟨(C.B.flip w).comp (ad k L v).toLinearMap,?_⟩
    intro x hx y hy
    change C.B (ad k L v ⁅x,y⁆) w = _
    rw [ad_apply,swap_lie k v]
    exact C.forms.transfer ha hb ab hx hy hv hw
  | zero => exact ⟨0,fun _ _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g,fun v hv w hw => by rw [LinearMap.add_apply,hf v hv w hw,hg v hv w hw,add_lie,map_add,LinearMap.add_apply]⟩
  | smul r x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨r • f,fun v hv w hw => by rw [LinearMap.smul_apply,hf v hv w hw,smul_lie,map_smul,LinearMap.smul_apply]⟩

omit [FiniteDimensional k L] in
theorem represents_H (ha : a ≠ 0) {z : L} (hz : z ∈ T.H) : ∃ f, C.Represents a z f := by
  obtain ⟨b,c,hb,hc,ab,ac,bc⟩ := (by decide : ∀ i : Index 2,
    ∃ j l, j ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l) a
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (T.split_H hb hc bc hz)
  obtain ⟨f,hf⟩ := C.represents_J ha hb ab hx
  obtain ⟨g,hg⟩ := C.represents_J ha hc ac hy
  exact ⟨f+g,fun v hv w hw => by rw [LinearMap.add_apply,hf v hv w hw,hg v hv w hw,add_lie,map_add,LinearMap.add_apply]⟩

theorem exists_pair (ha : a ≠ 0) :
    ∃ P : LinearMap.BilinForm k L, ∀ z ∈ T.H, C.Represents a z (P z) := by
  let E := Module.finBasis k T.H
  choose f hf using fun i => C.represents_H ha (E i).property
  obtain ⟨P,hP⟩ := (E.constr k f).exists_extend
  refine ⟨P,?_⟩
  intro z hz x hx y hy
  have e : (P.flip ⁅x,y⁆).domRestrict T.H =
      ((C.B.flip y).comp (ad k L x).toLinearMap).domRestrict T.H := by
    apply E.ext
    intro i
    change (P.comp T.H.subtype) (E i) ⁅x,y⁆ = C.B (ad k L x (E i).val) y
    rw [hP,E.constr_basis,ad_apply,swap_lie k x (E i).val]
    exact hf i x hx y hy
  rw [swap_lie k z x,← ad_apply (k := k) x z]
  exact DFunLike.congr_fun e ⟨z,hz⟩

noncomputable def pair (ha : a ≠ 0) := (C.exists_pair ha).choose

theorem pair_apply (ha : a ≠ 0) {z : L} (hz : z ∈ T.H)
    {x y : L} (hx : x ∈ T.X a) (hy : y ∈ T.X a) :
    C.pair ha z ⁅x,y⁆ = C.B ⁅z,x⁆ y := (C.exists_pair ha).choose_spec z hz x hx y hy

omit [FiniteDimensional k L] in
theorem mem_N_pair (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (z : T.H)
    (za : C.r a z = 0) (zb : C.r b z = 0) : z ∈ C.N := by
  rw [C.mem_N]
  intro i hi
  have cases : ∀ i j l : Index 2, i ≠ 0 → j ≠ 0 → i ≠ j → l ≠ 0 →
      l = i ∨ l = j ∨ l = i+j := by decide
  rcases cases a b i ha hb ab hi with rfl | rfl | rfl
  · exact za
  · exact zb
  · rw [C.add ha hb ab,za,zb,add_zero]

theorem pair_kill (ha : a ≠ 0) (z : T.H) (h : ∀ t ∈ T.J a, C.pair ha z t = 0) :
    ∀ x ∈ T.X a, ⁅z.val,x⁆ = 0 := by
  intro x hx
  have m : ⁅z.val,x⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) z.2 hx
  apply congrArg (fun u : T.X a => u.val) ((C.forms.nd a ha).1 ⟨_,m⟩ ?_)
  intro y
  exact (C.pair_apply ha z.2 hx y.2).symm.trans (h _ (pair_mem hx y.2))

variable [IsAlgClosed k]

include C in
/-- The action detects every element of H after adjoining one scalar coordinate. -/
theorem dim_J (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) :
    finrank k T.H ≤ 1 + finrank k (T.J a) := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  let P := ((C.pair ha).flip.domRestrict (T.J a)).flip.domRestrict T.H
  let F : T.H →ₗ[k] k × Module.Dual k (T.J a) := ((C.r b).domRestrict T.H).prod P
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hbz : C.r b z = 0 := congrArg Prod.fst hz
    have hp : P z = 0 := congrArg Prod.snd hz
    have kill := C.pair_kill ha z (fun t ht => DFunLike.congr_fun hp ⟨t,ht⟩)
    obtain ⟨x,hx,nx,_⟩ := C.common ha
    have haz := C.unique ha z hx nx ((kill x hx).trans (zero_smul k x).symm)
    exact C.faithful rank full ha (C.mem_N_pair ha hb ab z haz hbz) kill
  simpa only [finrank_prod,finrank_self,Subspace.dual_finrank_eq] using finrank_le_finrank_of_injective inj

theorem J_eq (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) :
    T.J a = T.H ⊓ LinearMap.ker (C.r a) := by
  have le : T.J a ≤ T.H ⊓ LinearMap.ker (C.r a) := by
    refine le_inf (T.normal a).1 (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact C.own a ha _ hx _ hy
  have lt : T.H ⊓ LinearMap.ker (C.r a) < T.H := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    obtain ⟨i,hi⟩ := pick_bit ha
    obtain ⟨t,_,ht⟩ := C.toral_lift i
    have e : C.r a t = 0 := (h t.2).2
    rw [ht a ha,hi,map_one] at e
    exact one_ne_zero e
  by_contra ne
  have h₁ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)
  have h₂ := Submodule.finrank_lt_finrank_of_lt lt
  have h₃ := C.dim_J rank full ha
  omega

theorem N_mem_J (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {z : T.H} (hz : z ∈ C.N) :
    z.val ∈ T.J a := by
  rw [C.J_eq rank full ha]
  exact ⟨z.2,(C.mem_N z).mp hz a ha⟩

omit [IsAlgClosed k] in
theorem pair_swap (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) {z t : L}
    (hz : z ∈ T.J b) (ht : t ∈ T.J a) : C.pair ha z t = C.pair hb t z := by
  induction ht using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hu
    rw [C.pair_apply ha ((T.normal b).1 hz) hx hy]
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨v,hv,w,hw,rfl⟩ := hv
      rw [C.pair_apply hb (T.same_mem_H hx hy) hv hw]
      exact C.forms.transfer hb ha ab.symm hv hw hx hy
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,add_lie,map_add,LinearMap.add_apply,hx,hy]
    | smul r x _ hx => rw [map_smul,smul_lie,map_smul,LinearMap.smul_apply,hx]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,LinearMap.add_apply,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,LinearMap.smul_apply,hx]

theorem pair_symm (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {z t : T.H}
    (hz : z ∈ C.N) (ht : t ∈ C.N) : C.pair ha z t = C.pair ha t z := by
  obtain ⟨b,c,hb,hc,ab,ac,bc⟩ := (by decide : ∀ i : Index 2,
    ∃ j l, j ≠ 0 ∧ l ≠ 0 ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l) a
  have Z := fun {i} (hi : i ≠ 0) => C.N_mem_J rank full hi hz
  have U := fun {i} (hi : i ≠ 0) => C.N_mem_J rank full hi ht
  rw [C.pair_swap ha hb ab (Z hb) (U ha),C.pair_swap hb hc bc (U hc) (Z hb),
    C.pair_swap hc ha ac.symm (Z ha) (U hc)]

/-- The restriction is independent of both the root and the chosen extensions. -/
noncomputable def P : LinearMap.BilinForm k C.N :=
  let i := T.H.subtype.comp C.N.subtype
  (C.pair (by decide : (![1,0] : Index 2) ≠ 0)).compl₁₂ i i

theorem P_eq (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (z t : C.N) :
    C.P z t = C.pair ha z.val t.val := by
  let p : Index 2 := ![1,0]
  have hp : p ≠ 0 := by decide
  change C.pair hp z.val t.val = _
  by_cases e : p = a
  · subst a; rfl
  rw [C.pair_swap hp ha e (C.N_mem_J rank full ha z.2) (C.N_mem_J rank full hp t.2),
    C.pair_symm rank full ha t.2 z.2]

include C in
omit [IsAlgClosed k] in
/-- The toral element dual to a under the binary symplectic form. -/
theorem exists_axis (ha : a ≠ 0) : ∃ t : T.H,
    ∀ b : Index 2, ∀ x ∈ T.X b, ⁅t.val,x⁆ = if b = 0 ∨ b = a then 0 else x := by
  obtain ⟨p,hp,_⟩ := C.toral_lift 0
  obtain ⟨q,hq,_⟩ := C.toral_lift 1
  refine ⟨scalar k (a 1) • p + scalar k (a 0) • q,?_⟩
  intro b x hx
  have e : ∀ i j : Index 2, i ≠ 0 → i 1 * j 0 + i 0 * j 1 =
      if j = 0 ∨ j = i then 0 else 1 := by decide
  change ⁅scalar k (a 1) • p.val + scalar k (a 0) • q.val,x⁆ = _
  rw [add_lie,smul_lie,smul_lie,← ad_apply (k := k) p.val,← ad_apply (k := k) q.val,hp,hq,
    hx 0,hx 1,smul_smul,smul_smul,← add_smul,← map_mul,← map_mul,← map_add,e a b ha]
  split <;> simp

noncomputable def axis (ha : a ≠ 0) : T.H := (C.exists_axis ha).choose

omit [IsAlgClosed k] in
theorem axis_act (ha : a ≠ 0) {x : L} (hx : x ∈ T.X b) :
    ⁅(C.axis ha).val,x⁆ = if b = 0 ∨ b = a then 0 else x :=
  (C.exists_axis ha).choose_spec b x hx

omit [IsAlgClosed k] in
theorem axis_eval (ha : a ≠ 0) (hb : b ≠ 0) : C.r b (C.axis ha) = if b = a then 0 else 1 := by
  obtain ⟨x,hx,nx,_⟩ := C.common hb
  apply C.unique hb _ hx nx
  rw [C.axis_act ha hx]
  by_cases e : b = a <;> simp [e,hb,ha]

theorem axis_mem (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) :
    (C.axis ha).val ∈ T.J a := by
  rw [C.J_eq rank full ha]
  exact ⟨(C.axis ha).2,by simpa using C.axis_eval ha ha⟩

theorem pair_axis (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {z : T.H} (hz : z ∈ C.N) :
    C.pair ha z (C.axis ha) = 0 := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  rw [C.pair_swap ha hb ab (C.N_mem_J rank full hb hz) (C.axis_mem rank full ha),
    ← (C.mem_N z).mp hz a ha]
  have m := C.N_mem_J rank full hb hz
  generalize z.val = u at m ⊢
  induction m using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hu
    rw [C.pair_apply hb (C.axis ha).2 hx hy,C.axis_act ha hx,ite_eq_right (not_or.mpr ⟨hb,ab.symm⟩),
      C.eval ha hb ab _ hx _ hy]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

omit [IsAlgClosed k] in
theorem axis_sub (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (t : T.H) (ht : C.r a t = 0) :
    t - C.r b t • C.axis ha ∈ C.N := by
  apply C.mem_N_pair ha hb ab <;>
    simp [map_sub,map_smul,ht,C.axis_eval ha ha,C.axis_eval ha hb,ab.symm]

theorem J_split (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (t : T.H) : t.val ∈ T.J a ↔ t - C.r b t • C.axis ha ∈ C.N := by
  rw [C.J_eq rank full ha]
  refine ⟨fun h => C.axis_sub ha hb ab t h.2,fun h => ⟨t.2,?_⟩⟩
  simpa [C.axis_eval ha ha] using (C.mem_N _).mp h a ha

omit [IsAlgClosed k] in
theorem residual_mem (ha : a ≠ 0) (x y : T.X a) :
    (⟨⁅x.val,y.val⁆,T.same_mem_H x.2 y.2⟩ : T.H) - C.B x y • C.axis ha ∈ C.N := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  rw [← C.eval hb ha ab.symm _ x.2 _ y.2]
  exact C.axis_sub ha hb ab _ (C.own a ha _ x.2 _ y.2)

/-- The N-component of a same-weight bracket. -/
noncomputable def K (ha : a ≠ 0) (x y : T.X a) : C.N := ⟨_,C.residual_mem ha x y⟩

theorem P_K (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (z : C.N) (x y : T.X a) :
    C.P z (C.K ha x y) = C.B ⁅z.val.val,x.val⁆ y := by
  rw [C.P_eq rank full ha]
  change C.pair ha z.val (⁅x.val,y.val⁆ - C.B x y • (C.axis ha).val) = _
  rw [map_sub,map_smul,C.pair_axis rank full ha z.2,smul_zero,sub_zero,C.pair_apply ha z.val.2 x.2 y.2]

theorem P_symm (rank : HasRank k L 2) (full : T.Full 8) : C.P.IsSymm := by
  constructor
  intro z t
  have ha : (![1,0] : Index 2) ≠ 0 := by decide
  rw [C.P_eq rank full ha,C.P_eq rank full ha]
  exact C.pair_symm rank full ha z.2 t.2

theorem P_nd (rank : HasRank k L 2) (full : T.Full 8) : C.P.Nondegenerate := by
  have left (z : C.N) (hz : ∀ t, C.P z t = 0) : z = 0 := by
    have ha : (![1,0] : Index 2) ≠ 0 := by decide
    apply Subtype.ext
    apply C.faithful rank full ha z.2
    intro x hx
    have m : ⁅z.val.val,x⁆ ∈ T.X ![1,0] := by simpa using T.bracket_mem (a := 0) z.val.2 hx
    apply congrArg (fun u : T.X ![1,0] => u.val) ((C.forms.nd _ ha).1 ⟨_,m⟩ ?_)
    intro y
    exact (C.P_K rank full ha z ⟨x,hx⟩ y).symm.trans (hz _)
  exact ⟨left,fun z hz => left z fun t => ((C.P_symm rank full).eq z t).trans (hz t)⟩

/-- Each of the three residual bracket maps spans the entire kernel. -/
theorem K_span (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) :
    Submodule.span k {z : C.N | ∃ x y, C.K ha x y = z} = ⊤ := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  let S := Submodule.span k {z : C.N | ∃ x y, C.K ha x y = z}
  let i := T.H.subtype.comp C.N.subtype
  let F : L →ₗ[k] L := LinearMap.id - (C.r b).smulRight (C.axis ha).val
  have le : T.J a ≤ (S.map i).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨C.K ha ⟨x,hx⟩ ⟨y,hy⟩,Submodule.subset_span ⟨_,_,rfl⟩,?_⟩
    change ⁅x,y⁆ - C.B x y • (C.axis ha).val = ⁅x,y⁆ - C.r b ⁅x,y⁆ • (C.axis ha).val
    rw [C.eval hb ha ab.symm _ hx _ hy]
  apply top_unique
  intro z _
  obtain ⟨t,ht,eq⟩ := le (C.N_mem_J rank full ha z.2)
  change t.val.val = z.val.val - C.r b z.val • (C.axis ha).val at eq
  rw [(C.mem_N z.val).mp z.2 b hb,zero_smul,sub_zero] at eq
  exact (show t = z from Subtype.ext (Subtype.ext eq)) ▸ ht

end LieCharTwo.Frame.Characters
