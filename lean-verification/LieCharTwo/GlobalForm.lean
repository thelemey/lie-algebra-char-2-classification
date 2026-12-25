import LieCharTwo.Alternating

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- The extension from one weight is symmetric on the full bracket space J_a. -/
theorem pair_J_symm (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0)
    {z t : L} (hz : z ∈ T.J a) (ht : t ∈ T.J a) : C.pair ha z t = C.pair ha t z := by
  induction ht using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hy
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v,hv,w,hw,rfl⟩ := hw
      have eq (x y v w : T.X a) : C.pair ha ⁅x.val,y.val⁆ ⁅v.val,w.val⁆ =
          C.P (C.K ha x y) (C.K ha v w) := by
        rw [C.pair_apply ha (T.same_mem_H x.2 y.2) v.2 w.2,C.P_K rank full ha]
        change _ = C.B ⁅⁅x.val,y.val⁆ - C.B x y • (C.axis ha).val,v.val⁆ w
        rw [sub_lie,smul_lie,C.axis_act ha v.2,ite_eq_left (Or.inr rfl),smul_zero,sub_zero]
      rw [eq ⟨v,hv⟩ ⟨w,hw⟩ ⟨x,hx⟩ ⟨y,hy⟩,eq ⟨x,hx⟩ ⟨y,hy⟩ ⟨v,hv⟩ ⟨w,hw⟩]
      exact (C.P_symm rank full).eq _ _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,LinearMap.add_apply,hx,hy]
    | smul r x _ hx => rw [map_smul,map_smul,LinearMap.smul_apply,hx]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,LinearMap.add_apply,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,LinearMap.smul_apply,hx]

theorem pair_exchange (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (hb : b ≠ 0)
    {z t : L} (hz : z ∈ T.J b) (ht : t ∈ T.J a) : C.pair ha z t = C.pair hb t z := by
  by_cases e : a = b
  · subst b; exact C.pair_J_symm rank full ha hz ht
  exact C.pair_swap ha hb e hz ht

/-- Compatible functionals on the three J_a glue to a bilinear form on H. -/
theorem exists_zero_form (rank : HasRank k L 2) (full : T.Full 8) :
    ∃ G : LinearMap.BilinForm k L, ∀ z ∈ T.H, ∀ a (ha : a ≠ 0), ∀ t ∈ T.J a,
      G z t = C.pair ha z t := by
  have ex (z : T.H) : ∃ f : Module.Dual k L, ∀ a (ha : a ≠ 0), ∀ t ∈ T.J a,
      f t = C.pair ha z t := by
    have hp : (![1,0] : Index 2) ≠ 0 := by decide
    have hq : (![0,1] : Index 2) ≠ 0 := by decide
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (T.split_H hp hq (by decide) z.2)
    refine ⟨(C.pair hp).flip x + (C.pair hq).flip y,?_⟩
    intro i hi t ht
    change C.pair hp t x + C.pair hq t y = _
    rw [← e,map_add,LinearMap.add_apply,C.pair_exchange rank full hp hi ht hx,
      C.pair_exchange rank full hq hi ht hy]
  let E := Module.finBasis k T.H
  choose f hf using fun i => ex (E i)
  obtain ⟨G,hG⟩ := (E.constr k f).exists_extend
  refine ⟨G,?_⟩
  intro z hz i hi t ht
  have h : (G.flip t).domRestrict T.H = ((C.pair hi).flip t).domRestrict T.H := by
    apply E.ext
    intro j
    change (G.comp T.H.subtype) (E j) t = _
    rw [hG,E.constr_basis]
    exact hf j i hi t ht
  exact DFunLike.congr_fun h ⟨z,hz⟩

/-- Orthogonal sum along the weight decomposition. -/
def Graded (F : LinearMap.BilinForm k L) : Prop :=
  (∀ a b, a ≠ b → ∀ x ∈ T.X a, ∀ y ∈ T.X b, F x y = 0) ∧
  (∀ a, a ≠ 0 → ∀ x ∈ T.X a, ∀ y ∈ T.X a, F x y = C.B x y) ∧
  ∀ z ∈ T.H, ∀ a (ha : a ≠ 0), ∀ t ∈ T.J a, F z t = C.pair ha z t

theorem exists_graded (rank : HasRank k L 2) (full : T.Full 8) :
    ∃ F : LinearMap.BilinForm k L, C.Graded F := by
  obtain ⟨G,hG⟩ := C.exists_zero_form rank full
  choose p fix kill using T.selector
  let D (a : Index 2) := if a = 0 then G else C.B
  let F : LinearMap.BilinForm k L := ∑ a, (D a).compl₁₂ (p a) (p a)
  have eval {a : Index 2} {x : L} (hx : x ∈ T.X a) (y : L) : F x y = D a x (p a y) := by
    simp only [F,LinearMap.sum_apply,LinearMap.compl₁₂_apply]
    rw [Finset.sum_eq_single a,fix a x hx]
    · intro b _ ba
      rw [kill b a ba.symm x hx,map_zero,LinearMap.zero_apply]
    · simp
  refine ⟨F,?_,?_,?_⟩
  · intro a b ab x hx y hy
    rw [eval hx,kill a b ab.symm y hy,map_zero]
  · intro a ha x hx y hy
    rw [eval hx,fix a y hy,show D a = C.B from ite_eq_right ha]
  · intro z hz a ha t ht
    rw [eval (a := 0) hz,fix 0 t ((T.normal a).1 ht),show D 0 = G from ite_eq_left rfl]
    exact hG z hz a ha t ht

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] in
theorem on_weights (T : Frame k L 2) {Q : L → Prop} (x : L)
    (mem : ∀ i, ∀ v ∈ T.X i, Q v) (add : ∀ u v, Q u → Q v → Q (u+v)) : Q x :=
  Submodule.iSup_induction (motive := Q) T.X (by rw [T.span_weights]; trivial : x ∈ _)
    mem (mem 0 0 (Submodule.zero_mem _)) add

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem on_J (T : Frame k L 2) {Q : L → Prop} {x : L} (hx : x ∈ T.H)
    (mem : ∀ i, i ≠ 0 → ∀ v ∈ T.J i, Q v) (add : ∀ u v, Q u → Q v → Q (u+v)) : Q x := by
  have hp : (![1,0] : Index 2) ≠ 0 := by decide
  have hq : (![0,1] : Index 2) ≠ 0 := by decide
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (T.split_H hp hq (by decide) hx)
  exact add u v (mem _ hp u hu) (mem _ hq v hv)

variable {C} {F : LinearMap.BilinForm k L}

theorem Graded.symm (g : C.Graded F) (rank : HasRank k L 2) (full : T.Full 8) (x y : L) :
    F x y = F y x := by
  induction x using on_weights T with
  | add x y hx hy => rw [map_add,LinearMap.add_apply,map_add,hx,hy]
  | mem i x hx =>
    induction y using on_weights T with
    | add u v hu hv => rw [map_add,map_add,LinearMap.add_apply,hu,hv]
    | mem j y hy =>
      by_cases ij : i = j
      · subst j
        by_cases hi : i = 0
        · subst i
          apply on_J T (Q := fun u => F u y = F y u) (x := x) hx
          · intro a ha u hu
            apply on_J T (Q := fun v => F u v = F v u) (x := y) hy
            · intro b hb v hv
              rw [g.2.2 _ ((T.normal a).1 hu) _ hb _ hv,g.2.2 _ ((T.normal b).1 hv) _ ha _ hu]
              exact C.pair_exchange rank full hb ha hu hv
            · intro r s hr hs; rw [map_add,map_add,LinearMap.add_apply,hr,hs]
          · intro r s hr hs; rw [map_add,map_add,LinearMap.add_apply,hr,hs]
        rw [g.2.1 i hi x hx y hy,g.2.1 i hi y hy x hx,C.sym]
      rw [g.1 i j ij x hx y hy,g.1 j i (Ne.symm ij) y hy x hx]

theorem Graded.alt (g : C.Graded F) (rank : HasRank k L 2) (full : T.Full 8) : F.IsAlt := by
  have add (x y : L) (hx : F x x = 0) (hy : F y y = 0) : F (x+y) (x+y) = 0 := by
    rw [map_add F,LinearMap.add_apply,map_add,map_add,hx,hy,zero_add,add_zero,g.symm rank full x y,
      ← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]
  intro x
  refine on_weights T (Q := fun v => F v v = 0) x ?_ add
  intro i v hv
  by_cases hi : i = 0
  · subst i
    refine on_J T (Q := fun u => F u u = 0) hv ?_ add
    intro j hj u hu
    induction hu using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x,hx,y,hy,rfl⟩ := ht
      obtain ⟨s,hs⟩ := square_H rank full hx
      rw [g.2.2 _ (T.same_mem_H hx hy) j hj _ (pair_mem hx hy),
        C.pair_apply hj (T.same_mem_H hx hy) hx hy,swap_lie k ⁅x,y⁆,← hs,C.action_alt rank full hj s.2 hy]
    | zero => simp
    | add x y _ _ hx hy => exact add x y hx hy
    | smul r x _ hx => rw [map_smul F,LinearMap.smul_apply,map_smul,hx,smul_zero,smul_zero]
  rw [g.2.1 i hi v hv v hv]
  exact C.forms.alt i hi ⟨v,hv⟩

omit [IsAlgClosed k] in
theorem Graded.inv_zero (g : C.Graded F) {x y z : L} (hx : x ∈ T.H) (hy : y ∈ T.H)
    (hz : z ∈ T.H) : F ⁅x,y⁆ z = F y ⁅x,z⁆ := by
  apply on_J T (Q := fun u => F ⁅x,y⁆ u = F y ⁅x,u⁆) hz
  · intro a ha u hu
    rw [g.2.2 _ (T.same_mem_H (a := 0) hx hy) a ha _ hu,g.2.2 _ hy a ha _ ((T.normal a).2 _ hx _ hu)]
    exact C.pair_inv ha hx hy hu
  · intro u v hu hv; rw [map_add,lie_add,map_add,hu,hv]

theorem Graded.inv_weight (g : C.Graded F) (rank : HasRank k L 2) (full : T.Full 8)
    {x y z : L} (hx : x ∈ T.X a) (hy : y ∈ T.X b) (hz : z ∈ T.X c) : F ⁅x,y⁆ z = F y ⁅x,z⁆ := by
  have hm := T.bracket_mem hx hy
  have hn := T.bracket_mem hx hz
  by_cases e : a+b = c
  · subst c
    rw [show a+(a+b) = b from (by decide : ∀ i j : Index 2, i+(i+j)=j) _ _] at hn
    by_cases ha : a = 0
    · subst a
      rw [zero_add] at hm hz
      by_cases hb : b = 0
      · subst b; exact g.inv_zero hx hy hz
      rw [g.2.1 _ hb _ hm _ hz,g.2.1 _ hb _ hy _ hn]
      exact C.invH hb x hx y hy z hz
    by_cases hb : b = 0
    · subst b
      rw [add_zero] at hm hz
      rw [g.2.1 _ ha _ hm _ hz,g.2.2 _ hy _ ha _ (pair_mem hx hz),C.pair_apply ha hy hx hz,swap_lie k x y]
    by_cases ab : a = b
    · subst b
      rw [show a+a = 0 from (by decide : ∀ i : Index 2, i+i=0) a] at hm hz
      rw [g.symm rank full ⁅x,y⁆ z,g.2.2 _ hz _ ha _ (pair_mem hx hy),C.pair_apply ha hz hx hy,
        g.2.1 _ ha _ hy _ hn,C.sym,swap_lie k z x]
    have hc : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) _ _ ab
    rw [g.2.1 _ hc _ hm _ hz,g.2.1 _ hb _ hy _ hn]
    exact C.inv ha hb ab x hx y hy z hz
  have ne : b ≠ a+c := (by decide : ∀ i j l : Index 2, i+j ≠ l → j ≠ i+l) _ _ _ e
  rw [g.1 _ _ e _ hm _ hz,g.1 _ _ ne _ hy _ hn]

theorem Graded.inv (g : C.Graded F) (rank : HasRank k L 2) (full : T.Full 8) (x y z : L) :
    F ⁅x,y⁆ z = F y ⁅x,z⁆ := by
  induction x using on_weights T with
  | add u v hu hv => rw [add_lie,add_lie,map_add,LinearMap.add_apply,map_add,hu,hv]
  | mem i x hx =>
    induction y using on_weights T with
    | add u v hu hv => rw [lie_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hu,hv]
    | mem j y hy =>
      induction z using on_weights T with
      | add u v hu hv => rw [lie_add,map_add,map_add,hu,hv]
      | mem l z hz => exact g.inv_weight rank full hx hy hz

theorem Graded.nd (g : C.Graded F) (rank : HasRank k L 2) (full : T.Full 8) : F.Nondegenerate := by
  have stable {x z : L} (hz : z ∈ LinearMap.ker F) : ⁅x,z⁆ ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker] at hz ⊢
    ext y
    rw [g.inv rank full,hz,LinearMap.zero_apply,LinearMap.zero_apply]
  let I : LieIdeal k L := ⟨LinearMap.ker F,fun hz => stable hz⟩
  have bot : I = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with h | h
    · exact h
    obtain ⟨d,hd,x,hx,y,hy,ne⟩ := C.nonzero
    have e : x ∈ I := by rw [h]; trivial
    have zero : F x = 0 := e
    exact (ne (by rw [← g.2.1 d hd x hx y hy,zero,LinearMap.zero_apply])).elim
  have left (x : L) (hx : ∀ y, F x y = 0) : x = 0 := by
    have h : x ∈ I := show F x = 0 from LinearMap.ext hx
    rw [bot] at h
    exact h
  exact ⟨left,fun x hx => left x fun y => (g.symm rank full x y).trans (hx y)⟩

theorem Graded.on_N (g : C.Graded F) (rank : HasRank k L 2) (full : T.Full 8) (x y : C.N) :
    F x.val.val y.val.val = C.P x y := by
  have hp : (![1,0] : Index 2) ≠ 0 := by decide
  rw [g.2.2 _ x.val.2 _ hp _ (C.N_mem_J rank full hp y.2),C.P_eq rank full hp]

omit [IsAlgClosed k] in
theorem Graded.on_axis (g : C.Graded F) (ha : a ≠ 0) {t : L} (ht : t ∈ T.H) :
    F (C.axis ha).val t = C.r a t := by
  apply on_J T (Q := fun v => F (C.axis ha).val v = C.r a v) ht
  · intro j hj v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hu
      rw [g.2.2 _ (C.axis ha).2 _ hj _ (pair_mem hx hy),C.pair_apply hj (C.axis ha).2 hx hy,
        C.axis_act ha hx]
      by_cases e : j = a
      · subst j; simp [C.own a ha _ hx _ hy]
      rw [ite_eq_right (not_or.mpr ⟨hj,e⟩),C.eval ha hj (Ne.symm e) _ hx _ hy]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul r x _ hx => rw [map_smul,map_smul,hx]
  · intro x y hx hy; rw [map_add,map_add,hx,hy]

/-- Note 23 §3, including the global invariant form and all its restrictions. -/
theorem note23_three (rank : HasRank k L 2) (full : T.Full 8) :
    ∃ (D : T.Characters) (G : LinearMap.BilinForm k L), D.Graded G ∧ G.IsAlt ∧ G.Nondegenerate ∧
      (∀ x y z : L, G ⁅x,y⁆ z = G y ⁅x,z⁆) ∧ (∀ x y : D.N, G x.val.val y.val.val = D.P x y) ∧
      ∀ a (ha : a ≠ 0), ∀ z ∈ T.H, G (D.axis ha).val z = D.r a z := by
  obtain ⟨D,_⟩ := note23_one rank full
  obtain ⟨G,g⟩ := D.exists_graded rank full
  exact ⟨D,G,g,g.alt rank full,g.nd rank full,g.inv rank full,g.on_N rank full,
    fun _ ha _ hz => g.on_axis ha hz⟩

end LieCharTwo.Frame.Characters
