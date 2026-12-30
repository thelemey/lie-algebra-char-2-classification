import LieCharTwo.FullEight

namespace LieCharTwo.DualAxes

open Module LinearMap FanoDirections PencilTwist FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} {a b : I} {x y : L}

structure Axes (p : Data T) where
  dim : finrank k T.H = 2
  i : I
  j : I
  pair : Pair i j
  h : L
  t : L
  hm : h ∈ T.H
  tm : t ∈ T.H
  ih : p.χ i h = 0
  jh : p.χ j h = 1
  it : p.χ i t = 1
  jt : p.χ j t = 0

theorem make (p : Data T) (d : finrank k T.H = 2) (m : Pair a b) :
    ∃ z : Axes p, z.i = a ∧ z.j = b := by
  obtain ⟨h,hm,ih,jh⟩ := dual p m
  obtain ⟨t,tm,jt,it⟩ := dual p (PencilTwist.flip m)
  exact ⟨⟨d,a,b,m,h,t,hm,tm,ih,jh,it,jt⟩,rfl,rfl⟩

variable (z : Axes p)

def root (a : I) := p.χ a z.h • z.t + p.χ a z.t • z.h

def area : LinearMap.BilinForm k L :=
  LinearMap.mk₂ k (fun x y => p.χ z.i x * p.χ z.j y + p.χ z.j x * p.χ z.i y)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)

theorem mem (a : I) : root z a ∈ T.H :=
  T.H.add_mem (T.H.smul_mem _ z.tm) (T.H.smul_mem _ z.hm)

theorem roots (a b : I) : root z (a+b) = root z a + root z b := by
  simp only [root,p.add _ z.hm,p.add _ z.tm,add_smul]
  ac_rfl

theorem first : root z z.i = z.h := by simp [root,z.ih,z.it]
theorem second : root z z.j = z.t := by simp [root,z.jh,z.jt]

theorem isotropic (a : I) : p.χ a (root z a) = 0 := by
  simp only [root,map_add,map_smul,smul_eq_mul]
  rw [mul_comm,← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

theorem alternating (x : L) : area z x x = 0 := by
  change p.χ z.i x * p.χ z.j x + p.χ z.j x * p.χ z.i x = 0
  rw [mul_comm,← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

variable [FiniteDimensional k L]

include z in
theorem separate (m : Pair a b) (hx : x ∈ T.H) (hy : y ∈ T.H)
    (u : p.χ a x = p.χ a y) (v : p.χ b x = p.χ b y) : x = y := by
  have t := (coords p a b).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (surj p m),finrank_top,Module.finrank_prod,finrank_self,z.dim] at t
  have inj : Function.Injective (coords p a b) := ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (show finrank k (ker (coords p a b)) = 0 by omega))
  exact congrArg Subtype.val (inj (show coords p a b ⟨x,hx⟩ = coords p a b ⟨y,hy⟩ from Prod.ext u v))

theorem resolve (hx : x ∈ T.H) : x = p.χ z.i x • z.t + p.χ z.j x • z.h := by
  apply separate z z.pair hx (T.H.add_mem (T.H.smul_mem _ z.tm) (T.H.smul_mem _ z.hm))
  · simp [z.it,z.ih]
  simp [z.jt,z.jh]

theorem evaluate (a : I) (hx : x ∈ T.H) : area z (root z a) x = p.χ a x := by
  have t := congrArg (p.χ a) (resolve z hx)
  change p.χ z.i (root z a) * p.χ z.j x + p.χ z.j (root z a) * p.χ z.i x = _
  rw [t]
  simp only [root,map_add,map_smul,smul_eq_mul,z.it,z.jt,z.ih,z.jh]
  ring

theorem cross (m : Pair a b) : p.χ b (root z a) ≠ 0 := by
  intro u
  have e := separate z m (mem z a) T.H.zero_mem
    ((isotropic z a).trans (map_zero _).symm) (u.trans (map_zero _).symm)
  obtain ⟨v,hv,_,g⟩ := dual p (PencilTwist.flip m)
  have t := evaluate z a hv
  rw [e,map_zero,LinearMap.zero_apply,g] at t
  exact zero_ne_one t

end LieCharTwo.DualAxes
