import LieCharTwo.RootNorm
import LieCharTwo.Isotope
import LieCharTwo.Doubling

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters)
  {V : Type*} [AddCommGroup V] [Module k V] (A : Hurwitz k V)

abbrev iA : Index 2 := ![1,0]
abbrev iB : Index 2 := ![0,1]
abbrev iC : Index 2 := ![1,1]

structure Layout where
  X : V ≃ₗ[k] T.X iA
  Y : V ≃ₗ[k] T.X iB
  Z : V ≃ₗ[k] T.X iC
  bx : ∀ x y, C.B (X x) (X y) = A.b x y
  byy : ∀ x y, C.B (Y x) (Y y) = A.b x y
  bz : ∀ x y, C.B (Z x) (Z y) = A.b x y
  xy : ∀ x y, ⁅(X x).val,(Y y).val⁆ = (Z (A.m x y)).val

variable [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

theorem layout {d : ℕ} (rank : HasRank k L 2) (full : T.Full d) (big : 1 < d) :
    ∃ B : Hurwitz k (T.X iC), Nonempty (C.Layout B) := by
  have ha : iA ≠ 0 := by decide
  have hb : iB ≠ 0 := by decide
  have hc : iC ≠ 0 := by decide
  have ab : iA ≠ iB := by decide
  have ca : iC ≠ iA := by decide
  have eq : iA+iB = iC := by decide
  have h : finrank k (T.X iC) = d := full.2 iC hc
  obtain ⟨B,l,r,e,g,t,w⟩ := Polar.isotope (C.norm rank full big ha hb ab)
    (C.norm rank full big hb ha ab.symm) (C.norm rank full big hc ha ca) (mix (T := T) eq)
    (h.symm ▸ full.1) ((full.2 iA ha).trans h.symm) ((full.2 iB hb).trans h.symm)
    (C.compose rank full big ha hb ab hc ca eq)
  refine ⟨B,⟨⟨l,r,LinearEquiv.refl k _,g,t,?_,?_⟩⟩⟩
  · intro x y; rw [e]; rfl
  · intro x y; rw [← mix_val eq,w]; rfl

variable {C A} (F : C.Layout A)

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] in
theorem Layout.pull {W : Type*} [AddCommGroup W] [Module k W] {D : Hurwitz k W}
    (h : D.Matches A) (G : C.Layout A) : Nonempty (C.Layout D) := by
  obtain ⟨e,m,b⟩ := h
  refine ⟨⟨e.trans G.X,e.trans G.Y,e.trans G.Z,?_,?_,?_,?_⟩⟩
  · intro x y; exact (G.bx _ _).trans (b x y)
  · intro x y; exact (G.byy _ _).trans (b x y)
  · intro x y; exact (G.bz _ _).trans (b x y)
  · intro x y; simp only [LinearEquiv.trans_apply,G.xy,m]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem Layout.xz (x z : V) : ⁅(F.X x).val,(F.Z z).val⁆ = (F.Y (A.m (A.bar x) z)).val := by
  have t := T.bracket_mem (F.X x).2 (F.Z z).2
  rw [show iA+iC = iB by decide] at t
  obtain ⟨y,e⟩ := F.Y.surjective ⟨_,t⟩
  have w : (F.Y y).val = ⁅(F.X x).val,(F.Z z).val⁆ := congrArg Subtype.val e
  suffices y = A.m (A.bar x) z by rw [← w,this]
  apply A.toPolar.extB; intro v
  have h := C.inv (a := iA) (b := iB) (by decide) (by decide) (by decide)
    _ (F.X x).2 _ (F.Y v).2 (F.Z z).val (by rw [show iA+iB = iC by decide]; exact (F.Z z).2)
  rw [F.xy,← w,F.bz,F.byy,A.adjL] at h
  rw [A.toPolar.sym y,A.toPolar.sym (A.m _ _),h]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem Layout.yz (y z : V) : ⁅(F.Y y).val,(F.Z z).val⁆ = (F.X (A.m z (A.bar y))).val := by
  have t := T.bracket_mem (F.Y y).2 (F.Z z).2
  rw [show iB+iC = iA by decide] at t
  obtain ⟨x,e⟩ := F.X.surjective ⟨_,t⟩
  have w : (F.X x).val = ⁅(F.Y y).val,(F.Z z).val⁆ := congrArg Subtype.val e
  suffices x = A.m z (A.bar y) by rw [← w,this]
  apply A.toPolar.extB; intro v
  have h := C.inv (a := iB) (b := iA) (by decide) (by decide) (by decide)
    _ (F.Y y).2 _ (F.X v).2 (F.Z z).val (by rw [show iB+iA = iC by decide]; exact (F.Z z).2)
  rw [swap_lie k (F.Y y).val (F.X v).val,F.xy,← w,F.bz,F.bx,A.adjR] at h
  rw [A.toPolar.sym x,A.toPolar.sym (A.m _ _),h]

abbrev Tuple (k V : Type*) := k × k × V × V × V

noncomputable def axisA (C : T.Characters) : L := (C.axis (a := iA) (by decide)).val
noncomputable def axisB (C : T.Characters) : L := (C.axis (a := iB) (by decide)).val

noncomputable def Layout.total (F : C.Layout A) : Tuple k V →ₗ[k] L where
  toFun p := p.1 • C.axisA + p.2.1 • C.axisB + (F.X p.2.2.1).val + (F.Y p.2.2.2.1).val + (F.Z p.2.2.2.2).val
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add,Submodule.coe_add]; abel
  map_smul' r x := by simp [smul_add,smul_smul]

variable {d : ℕ} (rank : HasRank k L 2) (full : T.Full d) (big : 1 < d)
include rank full big

theorem Layout.sur : Function.Surjective F.total := by
  apply LinearMap.range_eq_top.mp; apply top_unique
  rw [← T.span_weights]; apply iSup_le
  intro a x hx
  rcases (by decide : ∀ a : Index 2, a = 0 ∨ a = iA ∨ a = iB ∨ a = iC) a with rfl | rfl | rfl | rfl
  · let t : T.H := ⟨x,hx⟩
    refine ⟨(C.r iB t,C.r iA t,0,0,0),?_⟩
    have e := C.tor_span (a := iA) (b := iB) rank full big (by decide) (by decide) (by decide) t
    simpa [Layout.total,axisA,axisB] using congrArg Subtype.val e.symm
  · obtain ⟨u,hu⟩ := F.X.surjective ⟨x,hx⟩
    exact ⟨(0,0,u,0,0),by simp [Layout.total,hu]⟩
  · obtain ⟨u,hu⟩ := F.Y.surjective ⟨x,hx⟩
    exact ⟨(0,0,0,u,0),by simp [Layout.total,hu]⟩
  · obtain ⟨u,hu⟩ := F.Z.surjective ⟨x,hx⟩
    exact ⟨(0,0,0,0,u),by simp [Layout.total,hu]⟩

theorem Layout.equiv [FiniteDimensional k V] : ∃ f : Tuple k V ≃ₗ[k] L, ∀ p, f p = F.total p := by
  have t := F.sur rank full big
  have e : finrank k (Tuple k V) = finrank k L := by
    have g : finrank k V = d := F.X.finrank_eq.trans (full.2 _ (by decide))
    rw [(regular_big rank full big).1]
    simp [Tuple,finrank_prod,g]; omega
  exact ⟨LinearEquiv.ofBijective F.total ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr t,t⟩,fun _ => rfl⟩

def table (A : Hurwitz k V) (x y : Tuple k V) : Tuple k V :=
  let (r,s,a,b,c) := x
  let (u,v,p,q,w) := y
  (A.b a p + A.b c w,A.b b q + A.b c w,
    s • p + v • a + A.m w (A.bar b) + A.m c (A.bar q),
    r • q + u • b + A.m (A.bar a) w + A.m (A.bar p) c,
    r • w + s • w + u • c + v • c + A.m a q + A.m p b)

set_option maxHeartbeats 800000 in
theorem Layout.bracket (x y : Tuple k V) : ⁅F.total x,F.total y⁆ = F.total (table A x y) := by
  obtain ⟨r,s,a,b,c⟩ := x
  obtain ⟨u,v,p,q,w⟩ := y
  have ha : iA ≠ 0 := by decide
  have hb : iB ≠ 0 := by decide
  have hc : iC ≠ 0 := by decide
  let h := (C.axis ha).val
  let t := (C.axis hb).val
  have H (i : Index 2) (l : L) (hl : l ∈ T.X i) := C.axis_act ha hl
  have J (i : Index 2) (l : L) (hl : l ∈ T.X i) := C.axis_act hb hl
  simp only [Layout.total,coe_mk,AddHom.coe_mk,table,axisA,axisB,add_lie,lie_add,smul_lie,lie_smul]
  rw [swap_lie k (F.X a).val h,swap_lie k (F.X a).val t,
    swap_lie k (F.Y b).val h,swap_lie k (F.Y b).val t,
    swap_lie k (F.Z c).val h,swap_lie k (F.Z c).val t,
    swap_lie k (F.Y b).val (F.X p).val,swap_lie k (F.Z c).val (F.X p).val,
    swap_lie k (F.Z c).val (F.Y q).val]
  unfold h t
  simp only [lie_self,H 0 _ (C.axis hb).2,J 0 _ (C.axis ha).2,H _ _ (F.X p).2,H _ _ (F.Y q).2,
    H _ _ (F.Z w).2,J _ _ (F.X p).2,J _ _ (F.Y q).2,J _ _ (F.Z w).2,H _ _ (F.X a).2,
    H _ _ (F.Y b).2,H _ _ (F.Z c).2,J _ _ (F.X a).2,J _ _ (F.Y b).2,J _ _ (F.Z c).2,
    F.xy,F.xz,F.yz,C.same_axis rank full big ha,C.same_axis rank full big hb,
    C.same_axis rank full big hc,F.bx,F.byy,F.bz,
    C.axis_sum rank full big ha hb (by decide) hc (by decide) (by decide)]
  simp [ha,hb,hc,show iA ≠ iB by decide,show iB ≠ iA by decide,show iC ≠ iA by decide,
    show iC ≠ iB by decide,smul_add,add_smul]
  abel

end LieCharTwo.Frame.Characters
