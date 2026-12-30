import LieCharTwo.PairMinor

namespace LieCharTwo.BasisJacobi

open Module LinearMap

variable {k V ι : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [LinearOrder ι]
  (b : Basis ι k V) (B : V →ₗ[k] V →ₗ[k] V)

omit [CharP k 2] [LinearOrder ι] in
include b in
theorem extend {P : V → Prop} (h : ∀ i, P (b i)) (z : P 0)
    (a : ∀ x y, P x → P y → P (x+y)) (c : ∀ (u : k) x, P x → P (u • x)) (x : V) : P x := by
  have t : x ∈ Submodule.span k (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction t using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => exact z
  | add x y _ _ u v => exact a x y u v
  | smul u x _ v => exact c u x v

variable (s : ∀ i j, B (b i) (b j) = B (b j) (b i)) (d : ∀ i, B (b i) (b i) = 0)

omit [CharP k 2] [LinearOrder ι] in
include s in
theorem swap (x y : V) : B x y = B y x := by
  have g : B = B.flip := b.ext (fun i => b.ext fun j => s i j)
  exact LinearMap.congr_fun (LinearMap.congr_fun g x) y

omit [LinearOrder ι] in
include k in
theorem twice (x : V) : x+x = 0 := by
  rw [← two_smul k,show (2 : k) = 0 from PairMinor.two (k := k),zero_smul]

omit [LinearOrder ι] in
include s d in
theorem alternating (x : V) : B x x = 0 := by
  refine extend b (P := fun y => B y y = 0) d (by simp) ?_ ?_ x
  · intro y z hy hz
    rw [map_add B,LinearMap.add_apply,map_add,map_add,hy,hz,zero_add,add_zero,swap b B s y z,twice (k := k)]
  intro u y hy
  rw [map_smul B,LinearMap.smul_apply,map_smul,hy,smul_zero,smul_zero]

def cyc (x y z : V) := B x (B y z) + (B y (B z x) + B z (B x y))

variable (h : ∀ i j l, i < j → j < l → cyc B (b i) (b j) (b l) = 0)

include s d h in
theorem permute (i j l : ι) : cyc B (b i) (b j) (b l) = 0 := by
  have r (x y z : V) : cyc B x y z = cyc B y z x := by unfold cyc; abel
  have f (x y z : V) : cyc B x y z = cyc B y x z := by
    rw [cyc,cyc,swap b B s z y,swap b B s x z,swap b B s y x,add_left_comm]
  have t (x y : ι) : cyc B (b x) (b x) (b y) = 0 := by
    rw [cyc,d,map_zero,add_zero,s y x,twice (k := k)]
  rcases lt_trichotomy i j with u|u|u
  · rcases lt_trichotomy j l with v|v|v
    · exact h i j l u v
    · subst l; rw [r,t]
    rcases lt_trichotomy i l with w|w|w
    · rw [f,r]; exact h i l j w v
    · subst l; rw [f,r,t]
    rw [r,r]; exact h l i j w u
  · subst j; exact t i l
  rcases lt_trichotomy i l with v|v|v
  · rw [f]; exact h j i l u v
  · subst l; rw [f,r,t]
  rcases lt_trichotomy j l with w|w|w
  · rw [r]; exact h j l i w v
  · subst l; rw [r,t]
  rw [f,r,r]; exact h l j i w u

omit [CharP k 2] [LinearOrder ι] in
include b in
theorem first {y z : V} (t : ∀ i, cyc B (b i) y z = 0) (x : V) : cyc B x y z = 0 := by
  refine extend b (P := fun x => cyc B x y z = 0) t (by simp [cyc]) ?_ ?_ x
  · intro x w hx hw
    suffices cyc B (x+w) y z = cyc B x y z + cyc B w y z by rw [this,hx,hw,add_zero]
    simp only [cyc,map_add,LinearMap.add_apply]
    abel
  intro c x hx
  simp only [cyc,map_smul,LinearMap.smul_apply,← smul_add]
  exact (congrArg (fun v => c • v) hx).trans (smul_zero c)

include s d h in
theorem all (x y z : V) : cyc B x y z = 0 := by
  have r (x y z : V) : cyc B x y z = cyc B y z x := by unfold cyc; abel
  apply first b
  intro i
  rw [r]
  apply first b
  intro j
  rw [r]
  apply first b
  intro l
  exact permute b B s d h l i j

include s d h in
theorem leibniz (x y z : V) : B x (B y z) = B (B x y) z + B y (B x z) := by
  have t := all b B s d h x y z
  rw [cyc,swap b B s z (B x y),swap b B s z x,add_comm (B y _)] at t
  apply add_right_cancel (b := B (B x y) z + B y (B x z))
  rw [t,twice (k := k)]

@[instance_reducible] def ring (s : ∀ i j, B (b i) (b j) = B (b j) (b i)) (d : ∀ i, B (b i) (b i) = 0)
    (h : ∀ i j l, i < j → j < l → cyc B (b i) (b j) (b l) = 0) : LieRing V where
  bracket x y := B x y
  add_lie x y z := by show B (x+y) z = _; rw [map_add,LinearMap.add_apply]
  lie_add x y z := map_add (B x) y z
  lie_self := alternating b B s d
  leibniz_lie := leibniz b B s d h

@[instance_reducible] def algebra (s : ∀ i j, B (b i) (b j) = B (b j) (b i)) (d : ∀ i, B (b i) (b i) = 0)
    (h : ∀ i j l, i < j → j < l → cyc B (b i) (b j) (b l) = 0) :
    letI := ring b B s d h; LieAlgebra k V :=
  let m := (inferInstance : Module k V)
  letI := ring b B s d h
  { toModule := m, lie_smul := fun c x y => map_smul (B x) c y }

end LieCharTwo.BasisJacobi
