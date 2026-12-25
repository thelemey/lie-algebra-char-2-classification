import LieCharTwo.DimensionsTwo
import LieCharTwo.Hurwitz

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

variable {d : ℕ} (rank : HasRank k L 2) (full : T.Full d) (big : 1 < d)

noncomputable def rootSq (x : T.X a) : T.H :=
  (square_big big rank full x.2).choose

theorem rootSq_act (x : T.X a) (v : L) : ⁅(rootSq rank full big x).val,v⁆ = ⁅x.val,⁅x.val,v⁆⁆ :=
  (square_big big rank full x.2).choose_spec v

theorem rootSq_add (x y : T.X a) : (rootSq rank full big (x+y)).val =
    (rootSq rank full big x).val + (rootSq rank full big y).val + ⁅x.val,y.val⁆ := by
  apply simple_ad_injective (k := k)
  ext v
  rw [ad_apply,ad_apply,rootSq_act,add_lie,add_lie,rootSq_act,rootSq_act,twice_lie k]
  simp only [Submodule.coe_add,add_lie,lie_add]
  abel

theorem rootSq_smul (x : T.X a) (r : k) : rootSq rank full big (r • x) = r^2 • rootSq rank full big x := by
  apply Subtype.ext
  apply simple_ad_injective (k := k)
  ext v
  rw [ad_apply,ad_apply,rootSq_act,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    smul_lie,smul_lie,lie_smul,smul_lie,rootSq_act,smul_smul,pow_two]

theorem rootSq_own (ha : a ≠ 0) (x : T.X a) : C.r a (rootSq rank full big x) = 0 := by
  by_cases hx : x.val = 0
  · have h : (rootSq rank full big x).val = 0 := by
      apply simple_ad_injective (k := k)
      ext v
      rw [ad_apply,ad_apply,rootSq_act,hx,zero_lie,zero_lie]
    rw [h,map_zero]
  apply C.unique ha _ x.2 hx
  rw [rootSq_act,lie_self,lie_zero,zero_smul]

noncomputable def value (b : Index 2) (x : T.X a) := C.r b (rootSq rank full big x)

theorem value_add (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x y : T.X a) :
    C.value rank full big b (x+y) = C.value rank full big b x + C.value rank full big b y + C.B x y := by
  unfold value
  rw [rootSq_add,map_add,map_add,C.eval hb ha ab.symm _ x.2 _ y.2]

theorem value_smul (x : T.X a) (r : k) : C.value rank full big b (r • x) = r^2 * C.value rank full big b x := by
  unfold value
  rw [rootSq_smul,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul]

noncomputable def norm (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) : Polar k (T.X a) where
  q := C.value rank full big b
  b := C.B.restrict (T.X a)
  add := C.value_add rank full big ha hb ab
  scale r x := C.value_smul rank full big x r
  nd x h := (C.forms.nd a ha).1 x h

include rank full big in
theorem same_axis (ha : a ≠ 0) (x y : T.X a) :
    ⁅x.val,y.val⁆ = C.B x y • (C.axis ha).val := by
  have t := C.residual_mem ha x y
  rw [C.N_bot_big rank full big,Submodule.mem_bot,sub_eq_zero] at t
  exact congrArg Subtype.val t

theorem sq_axis (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (x : T.X a) :
    rootSq rank full big x = (C.norm rank full big ha hb ab).q x • C.axis ha := by
  have t := C.axis_sub ha hb ab _ (C.rootSq_own rank full big ha x)
  rw [C.N_bot_big rank full big,Submodule.mem_bot,sub_eq_zero] at t
  exact t

theorem sq_other (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (hc : c ≠ 0) (ca : c ≠ a)
    (x : T.X a) (y : T.X c) : ⁅x.val,⁅x.val,y.val⁆⁆ = (C.norm rank full big ha hb ab).q x • y.val := by
  rw [← rootSq_act rank full big,C.sq_axis rank full big ha hb ab,
    Submodule.coe_smul_of_tower,smul_lie,C.axis_act ha y.2,ite_eq_right (not_or.mpr ⟨hc,ca⟩)]

def mix (eq : a+b = c) : T.X a →ₗ[k] T.X b →ₗ[k] T.X c where
  toFun x := T.move x eq
  map_add' x y := by ext z; change ad k L (x.val+y.val) z = _; rw [map_add]; rfl
  map_smul' r x := by ext z; change ad k L (r • x.val) z = _; rw [map_smul]; rfl

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] in
theorem mix_val (eq : a+b = c) (x : T.X a) (y : T.X b) :
    (mix eq x y).val = ⁅x.val,y.val⁆ := ad_apply _ _

theorem compose (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (hc : c ≠ 0) (ca : c ≠ a) (eq : a+b = c)
    (x : T.X a) (y : T.X b) : (C.norm rank full big hc ha ca).q (mix eq x y) =
      (C.norm rank full big ha hb ab).q x * (C.norm rank full big hb ha ab.symm).q y := by
  by_cases hx : x.val = 0
  · have g : x = 0 := Subtype.ext hx
    rw [g,map_zero,LinearMap.zero_apply,Polar.zero,Polar.zero,zero_mul]
  apply smul_left_injective k hx
  dsimp only
  rw [← C.sq_other rank full big hc ha ca ha ca.symm,mix_val,
    swap_lie k ⁅x.val,y.val⁆ x.val,C.sq_other rank full big ha hb ab hb ab.symm,
    lie_smul,swap_lie k ⁅x.val,y.val⁆ y.val,swap_lie k x.val y.val,
    C.sq_other rank full big hb ha ab.symm ha ab,smul_smul]

include rank full big in
theorem axis_sum (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (hc : c ≠ 0) (ca : c ≠ a) (cb : c ≠ b) :
    C.axis hc = C.axis ha + C.axis hb := by
  have t : C.axis hc - (C.axis ha + C.axis hb) ∈ C.N := by
    apply C.mem_N_pair ha hb ab <;> simp [map_sub,map_add,C.axis_eval ha ha,C.axis_eval ha hb,
      C.axis_eval hb ha,C.axis_eval hb hb,C.axis_eval hc ha,C.axis_eval hc hb,ca.symm,cb.symm,ab,ab.symm]
  rwa [C.N_bot_big rank full big,Submodule.mem_bot,sub_eq_zero] at t

include rank full big in
theorem tor_span (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) (t : T.H) :
    t = C.r b t • C.axis ha + C.r a t • C.axis hb := by
  have g : t - (C.r b t • C.axis ha + C.r a t • C.axis hb) ∈ C.N := by
    apply C.mem_N_pair ha hb ab <;> simp [map_sub,map_add,C.axis_eval ha ha,C.axis_eval ha hb,
      C.axis_eval hb ha,C.axis_eval hb hb,ab,ab.symm]
  rwa [C.N_bot_big rank full big,Submodule.mem_bot,sub_eq_zero] at g

end LieCharTwo.Frame.Characters
