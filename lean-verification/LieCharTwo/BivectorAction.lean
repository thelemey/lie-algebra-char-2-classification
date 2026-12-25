import LieCharTwo.Note24
import LieCharTwo.SquareFree

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

variable (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)

include rank full ha in
theorem fixed_bracket (u : C.U a) (x : T.X a) :
    ⁅u.val.val,x.val⁆ = C.B u.val x • (C.axis ha).val := by
  have t : C.K ha u x = 0 := by
    apply (C.P_nd rank full).2
    intro z
    rw [C.P_K rank full ha,← C.actionN_val,(C.mem_U (a := a) u.val).mp u.2]; simp
  exact sub_eq_zero.mp (congrArg (fun z : C.N => z.val.val) t)

include rank full ha hb ab in
theorem fixed_square (u : C.U a) (v : L) :
    ⁅u.val.val,⁅u.val.val,v⁆⁆ = C.q rank full b u.val • ⁅(C.axis ha).val,v⁆ := by
  have h : C.eta rank full ha hb ab u = 0 := by
    apply C.action_faith rank full ha; intro y
    rw [C.eta_act rank full ha hb ab,(C.mem_U (a := a) u.val).mp u.2]
  have t : sqH rank full u.val = C.q rank full b u.val • C.axis ha :=
    sub_eq_zero.mp (congrArg (fun z : C.N => z.val) h)
  rw [← sqH_act rank full,t,Submodule.coe_smul_of_tower,smul_lie]

include rank full ha in
theorem fixed_iso (hn : C.N ≠ ⊥) (u v : C.U a) : C.B u.val v.val = 0 := by
  exact C.U_isotropic rank full hn ha v.2 u.val u.2

include rank full ha hb ab in
theorem sqrt_fixed (hn : C.N ≠ ⊥) : ∃ t : C.U a →ₗ[k] k, ∀ u, t u ^ 2 = C.q rank full b u.val := by
  choose t ht using fun u : C.U a => IsAlgClosed.exists_pow_nat_eq (C.q rank full b u.val) (n := 2) (by decide)
  have add (x y : k) : (x+y)^2 = x^2+y^2 := by
    rw [add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_mul,add_zero]
  have inj (x y : k) (e : x^2 = y^2) : x = y := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [sub_eq_add_neg,add,neg_sq,e,← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]
  refine ⟨⟨⟨t,?_⟩,?_⟩,ht⟩
  · intro x y; apply inj; rw [ht,Submodule.coe_add,C.q_add rank full ha hb ab,add,ht,ht,
      C.fixed_iso rank full ha hn,add_zero]
  · intro r x; change t (r • x) = r * t x
    apply inj; rw [ht,Submodule.coe_smul_of_tower,C.q_smul,mul_pow,ht]

variable (e : a+b = c) (f : a+c = b)

def blocks (e : a+b = c) (f : a+c = b) : T.X a →ₗ[k] End k (T.X b × T.X c) where
  toFun x := T.offDiag x e f
  map_add' x y := by
    apply LinearMap.ext; intro z; apply Prod.ext <;> apply Subtype.ext
    · change ad k L (x.val+y.val) z.2 = _; rw [map_add]; rfl
    · change ad k L (x.val+y.val) z.1 = _; rw [map_add]; rfl
  map_smul' r x := by
    apply LinearMap.ext; intro z; apply Prod.ext <;> apply Subtype.ext
    · change ad k L (r • x.val) z.2 = _; rw [map_smul]; rfl
    · change ad k L (r • x.val) z.1 = _; rw [map_smul]; rfl

def diagN (b c : Index 2) (n : C.N) : End k (T.X b × T.X c) :=
  (C.actionN b n).prodMap (C.actionN c n)

omit [LieAlgebra.IsSimple k L] [IsAlgClosed k] [FiniteDimensional k L] in
theorem diagN_blocks (n : C.N) (x : T.X a) (w : T.X b × T.X c) :
    C.diagN b c n (blocks e f x w) = blocks e f x (C.diagN b c n w) + blocks e f (C.actionN a n x) w := by
  have t (v : L) : ad k L n.val.val (ad k L x v) =
      ad k L x (ad k L n.val.val v) + ad k L (C.actionN a n x) v := by
    simp only [ad_apply,C.actionN_val]; rw [leibniz_lie,add_comm]
  exact Prod.ext (Subtype.ext (t w.2)) (Subtype.ext (t w.1))

variable (hc : c ≠ 0) (ac : a ≠ c)
include rank full ha hb ab hc ac

theorem fixed_blocks (u : C.U a) (x : T.X a) (w : T.X b × T.X c) :
    blocks e f u.val (blocks e f x w) = blocks e f x (blocks e f u.val w) + C.B u.val x • w := by
  apply RootForms.block_bracket e f
  · intro y hy
    rw [C.fixed_bracket rank full ha,smul_lie,C.axis_act ha hy,ite_eq_right (not_or.mpr ⟨hb,ab.symm⟩)]
  · intro y hy
    rw [C.fixed_bracket rank full ha,smul_lie,C.axis_act ha hy,ite_eq_right (not_or.mpr ⟨hc,ac.symm⟩)]

variable (t : C.U a →ₗ[k] k) (ht : ∀ u, t u ^ 2 = C.q rank full b u.val)

def shifted (e : a+b = c) (f : a+c = b) (t : C.U a →ₗ[k] k) (u : C.U a) : End k (T.X b × T.X c) :=
  blocks e f u.val - t u • LinearMap.id

include ht in
theorem shifted_sq (u : C.U a) (w : T.X b × T.X c) :
    C.shifted e f t u (C.shifted e f t u w) = 0 := by
  have sq : blocks e f u.val (blocks e f u.val w) = C.q rank full b u.val • w := by
    apply Prod.ext <;> apply Subtype.ext
    · change ad k L u.val (ad k L u.val w.1) = C.q rank full b u.val • w.1.val
      rw [ad_apply,ad_apply,C.fixed_square rank full ha hb ab,C.axis_act ha w.1.2,
        ite_eq_right (not_or.mpr ⟨hb,ab.symm⟩)]
    · change ad k L u.val (ad k L u.val w.2) = C.q rank full b u.val • w.2.val
      rw [ad_apply,ad_apply,C.fixed_square rank full ha hb ab,C.axis_act ha w.2.2,
        ite_eq_right (not_or.mpr ⟨hc,ac.symm⟩)]
  have twice (v : T.X b × T.X c) : v + v = 0 := by
    rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  simp only [shifted,LinearMap.sub_apply,LinearMap.smul_apply,id_apply,map_sub,map_smul,sq,
    smul_sub,smul_smul,← pow_two,ht]
  rw [sub_eq_add_neg,neg_sub,twice]


theorem shift_cross (u : C.U a) (x : T.X a) (w : T.X b × T.X c) :
    C.shifted e f t u (blocks e f x w) = blocks e f x (C.shifted e f t u w) + C.B u.val x • w := by
  simp only [shifted,LinearMap.sub_apply,LinearMap.smul_apply,id_apply,map_sub,map_smul,
    C.fixed_blocks rank full ha hb ab e f hc ac]
  abel

variable (hn : C.N ≠ ⊥)
include hn

theorem shifted_comm (u v : C.U a) (w : T.X b × T.X c) :
    C.shifted e f t u (C.shifted e f t v w) = C.shifted e f t v (C.shifted e f t u w) := by
  let P := C.shifted e f t u
  change P (blocks e f v.val w - t v • w) = blocks e f v.val (P w) - t v • P w
  rw [map_sub,map_smul,C.shift_cross rank full ha hb ab e f hc ac,C.fixed_iso rank full ha hn,
    zero_smul,add_zero]

include ht in
theorem note25_free {m : ℕ} (u : Module.Basis (Fin m) k (C.U a)) :
    SquareFree.Free (fun i => C.shifted e f t (u i)) := by
  choose v hv using dual_test (C.B.restrict (T.X a)) (C.U a) (C.forms.nd a ha)
    (fun x y => C.sym x y) u
  apply SquareFree.free _ (fun j => blocks e f (v j))
  · exact fun i => C.shifted_sq rank full ha hb ab e f hc ac t ht (u i)
  · exact fun i j => C.shifted_comm rank full ha hb ab e f hc ac t hn (u i) (u j)
  intro i j w
  have h : C.B (u i).val (v j) = if j = i then 1 else 0 := hv j i
  rw [C.shift_cross rank full ha hb ab e f hc ac,h]
  by_cases h : i = j <;> simp [h,eq_comm]

def lifted (e : a+b = c) (f : a+c = b) (t : C.U a →ₗ[k] k) (u v : C.U a) : End k (T.X b × T.X c) :=
  (blocks e f u.val).comp (blocks e f v.val) + (t u * t v) • LinearMap.id

omit hn in
theorem lift_comm (u v : C.U a) (x : T.X a) (w : T.X b × T.X c) :
    C.lifted e f t u v (blocks e f x w) = blocks e f x (C.lifted e f t u v w) +
      blocks e f (biv (C.B.restrict (T.X a)) u.val v.val x) w := by
  have g : biv (C.B.restrict (T.X a)) u.val v.val x = C.B u.val x • v.val + C.B v.val x • u.val := rfl
  rw [g]
  simp only [lifted,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,id_apply,
    map_add,map_smul,C.fixed_blocks rank full ha hb ab e f hc ac u x,
    C.fixed_blocks rank full ha hb ab e f hc ac v x]
  abel

include ht

theorem shifted_kernel (n : C.N) (s : Finset (C.U a)) :
    ∃ w, w ≠ 0 ∧ C.diagN b c n w = 0 ∧ ∀ u ∈ s, blocks e f u.val w = t u • w := by
  have dp (u : C.U a) (w : T.X b × T.X c) :
      C.diagN b c n (C.shifted e f t u w) = C.shifted e f t u (C.diagN b c n w) := by
    simp only [shifted,LinearMap.sub_apply,LinearMap.smul_apply,id_apply,map_sub,map_smul,
      C.diagN_blocks e f n,(C.mem_U (a := a) u.val).mp u.2 n,map_zero,LinearMap.zero_apply,add_zero]
  have nil : ∃ w, w ≠ 0 ∧ C.diagN b c n w = 0 := by
    obtain ⟨x,hx,nx,g⟩ := C.common hb
    refine ⟨(⟨x,hx⟩,0),fun h => nx (congrArg (fun y : T.X b × T.X c => y.1.val) h),?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (C.actionN b n ⟨x,hx⟩).val = 0
      rw [C.actionN_val,g n.val,(C.mem_N n.val).mp n.2 b hb,zero_smul]
    · exact map_zero (C.actionN c n)
  obtain ⟨w,nw,kw,kill⟩ := SquareFree.common (C.shifted e f t) (C.diagN b c n)
    (C.shifted_sq rank full ha hb ab e f hc ac t ht)
    (C.shifted_comm rank full ha hb ab e f hc ac t hn) dp nil s
  exact ⟨w,nw,kw,fun u hu => sub_eq_zero.mp (kill u hu)⟩

/-- Note 25, formula (2), for any presentation as a finite sum of bivectors.
The difference has a nonzero invariant kernel, so no scalar ambiguity remains. -/
theorem note25_bivector {ι : Type*} [Fintype ι] (u v : ι → C.U a) (r : ι → k) (n : C.N)
    (rep : C.actionN a n = ∑ i, r i • biv (C.B.restrict (T.X a)) (u i).val (v i).val) :
    C.diagN b c n = ∑ i, r i • C.lifted e f t (u i) (v i) := by
  classical
  let D := C.diagN b c n
  let A := ∑ i, r i • C.lifted e f t (u i) (v i)
  have comm (x : T.X a) (w : T.X b × T.X c) :
      A (blocks e f x w) = blocks e f x (A w) + blocks e f (C.actionN a n x) w := by
    rw [rep]
    simp only [A,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      C.lift_comm rank full ha hb ab e f hc ac,smul_add,Finset.sum_add_distrib]
  have stable : ∀ x : T.X a, ∀ w ∈ ker (D-A), T.offDiag x e f w ∈ ker (D-A) := by
    intro x w hw
    change D w - A w = 0 at hw
    change D (blocks e f x w) - A (blocks e f x w) = 0
    rw [C.diagN_blocks e f n,comm,sub_eq_zero.mp hw,sub_self]
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  rcases C.forms.extreme full ha hb hc e f (ker (D-A)) stable with bot | top
  · obtain ⟨w,nw,kw,kill⟩ := C.shifted_kernel rank full ha hb ab e f hc ac t ht hn n
      (Finset.univ.image u ∪ Finset.univ.image v)
    have aw : A w = 0 := by
      unfold A; rw [LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hu := kill (u i) (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem u (Finset.mem_univ i))))
      have hv := kill (v i) (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem v (Finset.mem_univ i))))
      have l : C.lifted e f t (u i) (v i) w = 0 := by
        simp only [lifted,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,id_apply,
          hv,map_smul,hu,smul_smul,mul_comm (t (v i))]
        rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
      rw [LinearMap.smul_apply,l,smul_zero]
    have wmem : w ∈ ker (D-A) := by rw [mem_ker,LinearMap.sub_apply,aw,kw,sub_self]
    rw [bot,Submodule.mem_bot] at wmem
    exact (nw wmem).elim
  exact top
end LieCharTwo.Frame.Characters
