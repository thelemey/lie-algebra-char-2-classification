import LieCharTwo.FilteredLift

namespace LieCharTwo.RelativeMaps

open Module LinearMap Corrections FilteredDefect FilteredOrder

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (T : Submodule k V) (D : V → End k V)

def unary : Submodule k (End k V) where
  carrier := {u | ∀ t ∈ T, u t = 0 ∧ ∀ x, u (D t x) = D t (u x)}
  zero_mem' := by intro t _; simp
  add_mem' := by
    intro u v a b t h
    simp [(a t h).1,(b t h).1,(a t h).2,(b t h).2]
  smul_mem' := by intro c u a t h; simp [(a t h).1,(a t h).2]

def binary : Submodule k (C2 k V) where
  carrier := {C | (∀ x, C x x = 0) ∧ ∀ t ∈ T, (∀ y, C t y = 0) ∧
    ∀ x y, D t (C x y) = C (D t x) y + C x (D t y)}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro C B a b
    constructor
    · intro x; simp [a.1,b.1]
    intro t h
    constructor
    · intro y; simp [(a.2 t h).1,(b.2 t h).1]
    intro x y; simp [(a.2 t h).2,(b.2 t h).2]; abel
  smul_mem' := by
    intro c C a
    constructor
    · intro x; simp [a.1]
    intro t h; simp [(a.2 t h).1,(a.2 t h).2,smul_add]

structure Law (A : C2 k V) : Prop where
  alt : ∀ x, A x x = 0
  jac : insertions A A = 0
  act : ∀ t ∈ T, ∀ x, A t x = D t x

variable {T D} {A B : C2 k V}

theorem derive (a : Law T D A) (t : V) (ht : t ∈ T) (x y : V) :
    D t (A x y) = A (D t x) y + A x (D t y) := by
  have j : insertions A A t x y = 0 := by rw [a.jac]; rfl
  rw [cyclic,skew A a.alt t (A x y),skew A a.alt t y,map_neg,LinearMap.neg_apply,
    skew A a.alt x (A t y),neg_neg,a.act t ht,a.act t ht,a.act t ht] at j
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg,← neg_eq_zero]; convert j using 1; abel)

theorem admissible (a : Law T D A) (b : Law T D B) (u : End k V) (h : u-1 ∈ unary T D) :
    defect A B u ∈ binary T D := by
  constructor
  · intro x; rw [eval,a.alt,b.alt,map_zero,sub_zero]
  intro t ht
  have fix : u t = t := sub_eq_zero.mp (h t ht).1
  have comm (x : V) : u (D t x) = D t (u x) := by
    have g := (h t ht).2 x
    change u (D t x) - D t x = D t (u x - x) at g
    rw [map_sub] at g; exact sub_left_inj.mp g
  constructor
  · intro y; rw [eval,fix,a.act t ht,b.act t ht,comm,sub_self]
  intro x y
  rw [eval,map_sub,derive b t ht,← comm (A x y),derive a t ht,map_add,eval,eval,comm,comm]; abel

variable {p : Flag k V}

/-- The distinguished toral action on the associated graded equals the degree. -/
def Degree (p : Flag k V) (E : End k V) :=
  ∀ i, ∀ x ∈ p.F i, E x - (i : k) • x ∈ p.F (i+1)

theorem parity {t : V} (ht : t ∈ T) (deg : Degree p (D t)) (n : ℤ) (odd : (n : k) ≠ 0)
    (C : C2 k V) (h : C ∈ binary T D) (o : two p n C) : two p (n+1) C := by
  intro i j x hx y hy
  have a := o (i+1) j _ (deg i x hx) y hy
  have b := o i (j+1) x hx _ (deg j y hy)
  have c := deg _ _ (o _ _ x hx y hy)
  let S := p.F (i+j+(n+1))
  rw [show i+1+j+n = i+j+(n+1) by omega] at a
  rw [show i+(j+1)+n = i+j+(n+1) by omega] at b
  rw [show i+j+n+1 = i+j+(n+1) by omega] at c
  have v := S.sub_mem (S.add_mem a b) c
  rw [(h.2 t ht).2,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    map_sub,map_smul,Int.cast_add,Int.cast_add,add_smul,add_smul] at v
  apply (Submodule.smul_mem_iff S odd).mp
  convert v using 1
  abel

theorem odd [CharP k 2] {t : V} (ht : t ∈ T) (deg : Degree p (D t)) (n : ℤ)
    (hn : n = 3 ∨ n = 5) : ∀ C ∈ binary T D, two p n C → two p (n+1) C := by
  apply parity ht deg
  have h : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rcases hn with rfl|rfl <;> norm_num
  · rw [show (3 : k) = 2+1 by ring,h,zero_add]; exact one_ne_zero
  · rw [show (5 : k) = 2+2+1 by ring,h,zero_add,zero_add]; exact one_ne_zero

theorem relative (a : Law T D A) (f : End k V) (hf : f ∈ unary T D) : d1 A f ∈ binary T D := by
  refine ⟨alternating A a.alt f,fun t ht => ⟨?_,?_⟩⟩
  · intro y
    rw [d1_apply,(hf t ht).1,map_zero,LinearMap.zero_apply,zero_add,a.act t ht,a.act t ht,
      (hf t ht).2,sub_self]
  intro x y
  rw [d1_apply,map_sub,map_add,derive a t ht,derive a t ht,← (hf t ht).2 (A x y),
    derive a t ht,map_add,d1_apply,d1_apply,(hf t ht).2,(hf t ht).2]
  abel

theorem no_toral_rows (a : Law T D A) (C : C2 k V) (h : C ∈ binary T D)
    (t : V) (ht : t ∈ T) (x y : V) : d2 A C t x y = 0 := by
  have van := (h.2 t ht).1
  rw [d2_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,cyclic,cyclic,van,skew C h.1 t y,van,
    skew A a.alt t (C x y),a.act t ht,(h.2 t ht).2,a.act t ht,skew A a.alt t y,a.act t ht,
    skew C h.1 t (A x y),van]
  simp only [map_zero,LinearMap.zero_apply,neg_zero,zero_add,add_zero,map_neg,LinearMap.neg_apply,
    skew C h.1 x (D t y),neg_neg]
  abel

end LieCharTwo.RelativeMaps
