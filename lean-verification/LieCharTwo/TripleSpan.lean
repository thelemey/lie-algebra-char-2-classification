import LieCharTwo.PencilElimination

namespace LieCharTwo.TripleSpan

open Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  (D : V →ₗ[k] V →ₗ[k] End k V)

structure Laws : Prop where
  alt : ∀ x, D x x = 0
  cyclic : ∀ x y z, D x y z = D y z x + D x z y
  deriv : ∀ x y z w, ⁅D x y,D z w⁆ = D (D x y z) w + D z (D x y w)

def S : Submodule k (End k V) := Submodule.span k {A | ∃ x y, D x y = A}

theorem mem (x y : V) : D x y ∈ S D := Submodule.subset_span ⟨x,y,rfl⟩

variable (p : Laws D) {A B : End k V}

include p in
theorem sym (x y : V) : D x y = D y x := by
  have g := p.alt (x+y)
  rw [map_add D,LinearMap.add_apply,map_add,map_add,p.alt,p.alt,zero_add,add_zero] at g
  exact add_right_cancel (g.trans (PencilElimination.twice (k := k) (D y x)).symm)

include p in
theorem derivation (a : A ∈ S D) (x y : V) : ⁅A,D x y⁆ = D (A x) y + D x (A y) := by
  induction a using Submodule.span_induction with
  | mem u e => obtain ⟨z,w,rfl⟩ := e; exact p.deriv z w x y
  | zero => simp
  | add u v _ _ s t =>
    rw [add_lie,s,t]
    simp only [LinearMap.add_apply,map_add]
    abel
  | smul c u _ s =>
    rw [smul_lie,s]
    simp only [LinearMap.smul_apply,map_smul,smul_add]

include p in
theorem closed (a : A ∈ S D) (b : B ∈ S D) : ⁅A,B⁆ ∈ S D := by
  induction b using Submodule.span_induction with
  | mem u e =>
    obtain ⟨x,y,rfl⟩ := e
    rw [derivation D p a]
    exact (S D).add_mem (mem D _ _) (mem D _ _)
  | zero => simp
  | add u v _ _ s t => rw [lie_add]; exact (S D).add_mem s t
  | smul c u _ s => rw [lie_smul]; exact (S D).smul_mem _ s

theorem flip (A B : End k V) : ⁅A,B⁆ = ⁅B,A⁆ := by
  rw [← lie_skew]
  exact neg_eq_of_add_eq_zero_right (PencilElimination.twice (k := k) _)

theorem action (A B : End k V) (x : V) : ⁅A,B⁆ x = A (B x) + B (A x) := by
  change A (B x) - B (A x) = _
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (PencilElimination.twice (k := k) (B (A x)))]

private theorem add_two {A : Type*} [AddCommGroup A] {a b x y : A}
    (e : a+a = 0) (f : b+b = 0) (g : x + (a+a) + (b+b) = y) : x = y := by
  rwa [e,f,add_zero,add_zero] at g

private theorem add_three {A : Type*} [AddCommGroup A] {a b c x y : A}
    (e : a+a = 0) (f : b+b = 0) (h : c+c = 0) (g : x + (a+a) + (b+b) + (c+c) = y) : x = y := by
  rwa [e,f,h,add_zero,add_zero,add_zero] at g

include p in
theorem even (A B C : S D) (x y z : V) :
    ⁅A.val,⁅B.val,C.val⁆ + D y z⁆ + D x (B.val z + C.val y) =
      (⁅⁅A.val,B.val⁆ + D x y,C.val⁆ + D (A.val y + B.val x) z) +
      (⁅B.val,⁅A.val,C.val⁆ + D x z⁆ + D y (A.val z + C.val x)) := by
  rw [lie_add,add_lie,lie_add,leibniz_lie,flip (D x y),derivation D p A.property,
    derivation D p B.property,derivation D p C.property]
  simp only [map_add,LinearMap.add_apply]
  rw [sym D p (C.val x) y]
  have e := PencilElimination.twice (k := k) (D (B.val x) z)
  have f := PencilElimination.twice (k := k) (D y (C.val x))
  apply add_two e f
  abel

include p in
theorem odd (A B C : End k V) (x y z : V) :
    A (B z + C y) + (⁅B,C⁆ + D y z) x =
      ((⁅A,B⁆ + D x y) z + C (A y + B x)) +
      (B (A z + C x) + (⁅A,C⁆ + D x z) y) := by
  simp only [map_add,LinearMap.add_apply,action]
  rw [p.cyclic x y z]
  have e := PencilElimination.twice (k := k) (B (A z))
  have f := PencilElimination.twice (k := k) (C (A y))
  have g := PencilElimination.twice (k := k) (D x z y)
  apply add_three e f g
  abel

end LieCharTwo.TripleSpan
