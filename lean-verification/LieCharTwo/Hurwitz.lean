import Mathlib

namespace LieCharTwo
open Module LinearMap

structure Polar (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  q : V → k
  b : LinearMap.BilinForm k V
  add : ∀ x y, q (x+y) = q x + q y + b x y
  scale : ∀ (c : k) x, q (c • x) = c^2 * q x
  nd : ∀ x, (∀ y, b x y = 0) → x = 0

structure Hurwitz (k V : Type*) [Field k] [AddCommGroup V] [Module k V] extends Polar k V where
  m : V →ₗ[k] V →ₗ[k] V
  o : V
  left : ∀ x, m o x = x
  right : ∀ x, m x o = x
  unit : q o = 1
  comp : ∀ x y, q (m x y) = q x * q y

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (P : Polar k V)

theorem Polar.zero : P.q 0 = 0 := by simpa using P.scale 0 0

theorem Polar.sym (x y : V) : P.b x y = P.b y x := by
  have g := P.add x y
  rw [add_comm x,P.add,add_comm (P.q y)] at g; exact (add_left_cancel g).symm

theorem Polar.extB {x y : V} (h : ∀ z, P.b x z = P.b y z) : x = y := by
  apply sub_eq_zero.mp; apply P.nd; intro z; simp [h z]

theorem Polar.iso {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k V]
    [FiniteDimensional k W] (R : Polar k W) (f : V →ₗ[k] W)
    (dim : finrank k V = finrank k W) (eq : ∀ x, R.q (f x) = P.q x) :
    ∃ e : V ≃ₗ[k] W, ∀ x, e x = f x := by
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply P.nd; intro y
    have g := eq (x+y)
    rw [map_add,hx,zero_add,eq,P.add,← eq x,hx,R.zero,zero_add] at g
    exact (add_left_cancel ((add_zero _).trans g)).symm
  exact ⟨LinearEquiv.ofBijective f ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩,fun _ => rfl⟩

end LieCharTwo
namespace LieCharTwo.Hurwitz
open Module LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (A : Hurwitz k V)

theorem leftB (x y z : V) : A.b (A.m x y) (A.m x z) = A.q x * A.b y z := by
  have h := A.comp x (y+z)
  rw [map_add,A.add,A.comp,A.comp,A.add,mul_add,mul_add] at h
  exact add_left_cancel h

theorem rightB (x y z : V) : A.b (A.m x z) (A.m y z) = A.q z * A.b x y := by
  have h := A.comp (x+y) z
  rw [map_add,LinearMap.add_apply,A.add,A.comp,A.comp,A.add,add_mul,add_mul,mul_comm (A.b x y)] at h
  exact add_left_cancel h

def bar (x : V) := A.b x A.o • A.o - x

theorem adjL (x y z : V) : A.b (A.m x y) z = A.b y (A.m (A.bar x) z) := by
  have g := A.leftB (x+A.o) y z
  simp only [map_add,LinearMap.add_apply,A.left,A.leftB,A.add,A.unit] at g
  simp only [bar,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,A.left,smul_eq_mul]
  linear_combination g

theorem adjR (x y z : V) : A.b (A.m y x) z = A.b y (A.m z (A.bar x)) := by
  have g := A.rightB y z (x+A.o)
  simp only [map_add,LinearMap.add_apply,A.right,A.rightB,A.add,A.unit] at g
  simp only [bar,map_sub,map_smul,A.right,smul_eq_mul]
  linear_combination g

theorem invL (x y : V) : A.m (A.bar x) (A.m x y) = A.q x • y := by
  apply A.toPolar.extB; intro z
  rw [A.toPolar.sym,← A.adjL,A.leftB,A.toPolar.sym z,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem invR (x y : V) : A.m (A.m y x) (A.bar x) = A.q x • y := by
  apply A.toPolar.extB; intro z
  rw [A.toPolar.sym,← A.adjR,A.rightB,A.toPolar.sym z,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem bar_add (x y : V) : A.bar (x+y) = A.bar x + A.bar y := by
  simp [bar,add_smul]; abel

theorem polarL (x y z : V) :
    A.m (A.bar x) (A.m y z) + A.m (A.bar y) (A.m x z) = A.b x y • z := by
  have h := A.invL (x+y) z
  simp only [A.bar_add,map_add,LinearMap.add_apply,A.add,add_smul,A.invL] at h
  exact add_left_cancel (a := A.q x • z + A.q y • z) (by rw [← h]; abel)

theorem polarR (x y z : V) :
    A.m (A.m z x) (A.bar y) + A.m (A.m z y) (A.bar x) = A.b x y • z := by
  have h := A.invR (x+y) z
  simp only [A.bar_add,map_add,LinearMap.add_apply,A.add,add_smul,A.invR] at h
  exact add_left_cancel (a := A.q x • z + A.q y • z) (by rw [← h]; abel)

variable [CharP k 2]

include A in
theorem negV (x : V) : -x = x := by
  apply A.toPolar.extB; intro y
  rw [map_neg,LinearMap.neg_apply]
  exact neg_eq_of_add_eq_zero_left (by rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul])

include A in
theorem eqV {x y : V} (h : x+y = 0) : x = y := by
  rw [← A.negV y,← eq_neg_iff_add_eq_zero.mpr h]

theorem alt (x : V) : A.b x x = 0 := by
  have h := A.add x x
  rw [← two_smul k,← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,
    zero_smul,A.toPolar.zero,zero_mul,zero_add] at h
  exact h.symm

theorem bar_bar (x : V) : A.bar (A.bar x) = x := by
  have h : A.b (A.bar x) A.o = A.b x A.o := by
    rw [bar,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,A.alt,smul_zero,zero_sub]
    exact neg_eq_of_add_eq_zero_left (by rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul])
  rw [bar,h,bar,sub_sub_cancel]

theorem bar_fix {x : V} (h : A.b x A.o = 0) : A.bar x = x := by rw [bar,h,zero_smul,zero_sub,A.negV]

theorem doubleR {v : V} (vo : A.b v A.o = 0) {y : V} (vy : A.b v y = 0) (x : V) :
    A.m (A.m x v) y = A.m (A.m x (A.bar y)) v := by
  have h := A.polarR v (A.bar y) x
  rw [A.bar_bar,A.bar_fix vo,show A.b v (A.bar y) = 0 by simp [bar,vo,vy],zero_smul] at h
  exact A.eqV h

theorem doubleL {v : V} (vo : A.b v A.o = 0) {x y : V} (vx : A.b v x = 0)
    (yo : A.b (A.m y v) A.o = 0) (xy : A.b x (A.m y v) = 0) :
    A.m x (A.m y v) = A.m (A.m y x) v := by
  have h := A.polarR x (A.m y v) A.o
  rw [A.left,A.left,A.bar_fix yo,xy,zero_smul] at h
  rw [A.eqV h,A.doubleR vo (show A.b v (A.bar x) = 0 by simp [bar,vo,vx]),A.bar_bar]

theorem doubleD {v : V} (vo : A.b v A.o = 0) (qv : A.q v = 1) {x y : V}
    (xo : A.b (A.m x v) A.o = 0) (yx : A.b y (A.m x v) = 0) :
    A.m (A.m x v) (A.m y v) = A.m (A.bar y) x := by
  have h := A.polarL y (A.m x v) v
  have t := A.invR v x
  rw [A.bar_fix vo,qv,one_smul] at t
  rw [t,A.bar_fix xo,yx,zero_smul] at h
  exact (A.eqV h).symm

theorem trace_one [IsAlgClosed k] : ∃ e, A.b e A.o = 1 ∧ A.m e e = e := by
  have t : ∃ y, A.b A.o y ≠ 0 := by
    by_contra! h
    have g := A.unit
    rw [A.nd _ h,A.toPolar.zero] at g
    exact zero_ne_one g
  obtain ⟨y,hy⟩ := t
  let x := (A.b A.o y)⁻¹ • y
  have hx : A.b x A.o = 1 := by rw [A.toPolar.sym]; simp [x,hy]
  obtain ⟨c,hc⟩ : ∃ c : k, c^2+c+A.q x = 0 := by
    let p : Polynomial k := Polynomial.X^2 + Polynomial.X + Polynomial.C (A.q x)
    have hp : p.degree ≠ 0 := by
      have g : p.degree = 2 := by unfold p; compute_degree!
      rw [g]; norm_num
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_root p hp
    exact ⟨c,by simpa [Polynomial.IsRoot,p] using hc⟩
  let e := x + c • A.o
  have he : A.b e A.o = 1 := by simp [e,hx,A.alt]
  have q : A.q e = 0 := by
    rw [show e = x + c • A.o from rfl,A.add,A.scale c A.o,A.unit,map_smul,hx,smul_eq_mul]
    linear_combination hc
  refine ⟨e,he,?_⟩
  have g := A.invL e A.o
  rw [A.right,bar,he,one_smul,map_sub,LinearMap.sub_apply,A.left,q,zero_smul,sub_eq_zero] at g
  exact g.symm

end LieCharTwo.Hurwitz
