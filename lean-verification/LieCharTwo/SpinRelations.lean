import LieCharTwo.CoreComm

namespace LieCharTwo.SpinRelations

open Module LinearMap SpinCore CoreComm

variable {k S V : Type*} [Field k] [CharP k 2] [LieRing S] [LieAlgebra k S]
  [AddCommGroup V] [Module k V]

/-- The identities needed after the character has been normalized. -/
structure Diagram (k S : Type*) [Field k] [LieRing S] [LieAlgebra k S] where
  t : S
  f : S
  h : S
  g : S
  d : Fin 6 → S
  u : Fin 4 → S
  r : Fin 4 → S
  v : Bool → Fin 4 → S
  tf : ⁅t,f⁆ = f
  uf : ∀ i, ⁅u i,f⁆ = 0
  rf : ∀ i, ⁅r i,f⁆ = 0
  ut : ∀ i, ⁅u i,t⁆ = 0
  tr : ∀ i, ⁅t,r i⁆ = r i
  uu : ∀ i j, ⁅u i,u j⁆ = 0
  rr : ∀ i j, ⁅r i,r j⁆ = 0
  ur : ∀ i j, ⁅u i,r j⁆ = if i = j then f else 0
  fd : ∀ i, ⁅f,d i⁆ = 0
  td : ∀ i, ⁅t,d i⁆ = d i
  ud : ∀ i j, ⁅u i,d j⁆ = 0 ∨ ∃ l, ⁅u i,d j⁆ = r l
  rd : ∀ i j, ⁅r i,d j⁆ = 0 ∨ ∃ l, ⁅r i,d j⁆ = u l
  dd : ⁅d 0,d 5⁆ = h
  hf : ⁅h,f⁆ = 0
  hv : ∀ b i, ⁅h,v b i⁆ = v b i
  tv : ∀ b i, ⁅t,v b i⁆ = 0 ∨ ⁅t,v b i⁆ = v b i
  fv : ∀ b i, ⁅f,v b i⁆ = u i ∨ ⁅f,v b i⁆ = r i
  uv : ∀ j b i, ∀ x ∈ ({u j,r j} : Set S),
    ⁅x,v b i⁆ = 0 ∨ ⁅x,v b i⁆ = t ∨ ⁅x,v b i⁆ = h+t ∨ ∃ l, ⁅x,v b i⁆ = d l
  vv : ⁅v false 0,v true 0⁆ = g
  span : ∀ M : Submodule k S, h ∈ M → t ∈ M → f ∈ M → g ∈ M →
    (∀ i, d i ∈ M) → (∀ i, u i ∈ M) → (∀ i, r i ∈ M) → (∀ b i, v b i ∈ M) → M = ⊤

variable (s : Diagram k S) (A B : S →ₗ[k] End k V)

structure Normal : Prop where
  lie : ∀ x y, A x * A y = A y * A x + A ⁅x,y⁆
  f : A s.f * A s.f = 1
  t : A s.t * A s.t = A s.t
  d : ∀ i, A (s.d i) * A (s.d i) = 0
  u : ∀ i, A (s.u i) * A (s.u i) = 0
  r : ∀ i, A (s.r i) * A (s.r i) = 0

variable (a : Normal s A) (b : Normal s B)

include a in
theorem apply_lie (x y : S) (w : V) : A x (A y w) = A y (A x w) + A ⁅x,y⁆ w :=
  LinearMap.congr_fun (a.lie x y) w

def core (a : Normal s A) : Core k V where
  F := A s.f
  T := A s.t
  U i := A (s.u i)
  R i := A (s.r i)
  ff x := LinearMap.congr_fun a.f x
  tt x := LinearMap.congr_fun a.t x
  tf x := by rw [apply_lie s A a,s.tf]
  uf i x := by rw [apply_lie s A a,s.uf,map_zero,LinearMap.zero_apply,add_zero]
  rf i x := by rw [apply_lie s A a,s.rf,map_zero,LinearMap.zero_apply,add_zero]
  ut i x := by rw [apply_lie s A a,s.ut,map_zero,LinearMap.zero_apply,add_zero]
  tr i x := by rw [apply_lie s A a,s.tr]
  u i x := LinearMap.congr_fun (a.u i) x
  r i x := LinearMap.congr_fun (a.r i) x
  uu i j x := by rw [apply_lie s A a,s.uu,map_zero,LinearMap.zero_apply,add_zero]
  rr i j x := by rw [apply_lie s A a,s.rr,map_zero,LinearMap.zero_apply,add_zero]
  ur i j x := by rw [apply_lie s A a,s.ur]; split <;> simp

structure EqualCore : Prop where
  f : A s.f = B s.f
  t : A s.t = B s.t
  u : ∀ i, A (s.u i) = B (s.u i)
  r : ∀ i, A (s.r i) = B (s.r i)

include a b in
theorem propagate {x y : S} (e : A x = B x) (g : A y = B y) : A ⁅x,y⁆ = B ⁅x,y⁆ := by
  have t := a.lie x y
  rw [e,g,b.lie] at t
  exact (add_left_cancel t).symm

def delta (x : S) := B x - A x

include a b in
theorem difference {x : S} (e : A x = B x) (y : S) (w : V) :
    A x (delta A B y w) = delta A B y (A x w) + delta A B ⁅x,y⁆ w := by
  simp only [delta,LinearMap.sub_apply,map_sub]
  rw [apply_lie s A a,e,apply_lie s B b]
  abel

include a b in
theorem comm {x y : S} (e : A x = B x) (g : A ⁅x,y⁆ = B ⁅x,y⁆) (w : V) :
    delta A B y (A x w) = A x (delta A B y w) := by
  rw [difference s A B a b e,show delta A B ⁅x,y⁆ = 0 by rw [delta,g,sub_self],LinearMap.zero_apply,add_zero]

include a b in
theorem eigen {x y : S} (e : A x = B x) (g : ⁅x,y⁆ = y) (w : V) :
    A x (delta A B y w) = delta A B y (A x w) + delta A B y w := by
  rw [difference s A B a b e,g]

end LieCharTwo.SpinRelations
