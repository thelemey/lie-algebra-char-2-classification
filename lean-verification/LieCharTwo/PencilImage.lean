import Mathlib

namespace LieCharTwo.PencilImage

open Module LinearMap

variable {k V W R S : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup R] [Module k R] [AddCommGroup S] [Module k S]

/-- Factor the square as inclusion after a surjection. No complement of its image is fixed. -/
structure Image (k V R : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup R] [Module k R] where
  m : V →ₗ[k] R
  i : R →ₗ[k] V
  onto : Function.Surjective m
  inj : Function.Injective i

def canonical (M : End k V) : Image k V (range M) :=
  ⟨M.rangeRestrict,(range M).subtype,by rintro ⟨x,y,rfl⟩; exact ⟨y,rfl⟩,Subtype.val_injective⟩

variable {p : Image k V R} {s : Image k W S} {F : LinearMap.BilinForm k V} {G : LinearMap.BilinForm k W}
  {B : LinearMap.BilinForm k R} {C : LinearMap.BilinForm k S}

/-- The pairing in §6 evaluated on arbitrary representatives. -/
def Induced (p : Image k V R) (F : LinearMap.BilinForm k V) (B : LinearMap.BilinForm k R) :=
  ∀ x y, B (p.m x) (p.m y) = F x (p.i (p.m y))

theorem exists_form (p : Image k V R) (F : LinearMap.BilinForm k V)
    (self : ∀ x y, F (p.i (p.m x)) y = F x (p.i (p.m y))) :
    ∃ B, Induced p F B := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective p.m (range_eq_top.mpr p.onto)
  have h (x : R) : p.m (g x) = x := LinearMap.congr_fun hg x
  refine ⟨F.comp g p.i,fun x y => ?_⟩
  change F (g (p.m x)) (p.i (p.m y)) = _
  rw [← self,h,self]

theorem nondegenerate (b : Induced p F B) (nd : F.Nondegenerate)
    (self : ∀ x y, F (p.i (p.m x)) y = F x (p.i (p.m y))) : B.Nondegenerate := by
  constructor
  · intro x hx
    obtain ⟨v,rfl⟩ := p.onto x
    apply p.inj
    rw [map_zero]
    apply nd.1
    intro w
    rw [self,← b,hx]
  · intro x hx
    obtain ⟨v,rfl⟩ := p.onto x
    apply p.inj
    rw [map_zero]
    apply nd.2
    intro w
    rw [← b,hx]

theorem alternating (b : Induced p F B) (alt : ∀ x, F x (p.i (p.m x)) = 0) : B.IsAlt := by
  intro x
  obtain ⟨v,rfl⟩ := p.onto x
  rw [b,alt]

theorem adjoint (b : Induced p F B) (c : Induced s G C)
    (Y : V →ₗ[k] W) (Z : W →ₗ[k] V) (y : R →ₗ[k] S) (z : S →ₗ[k] R)
    (pair : ∀ v w, G (Y v) w = F v (Z w))
    (left : ∀ v, y (p.m v) = s.m (Y v)) (right : ∀ w, z (s.m w) = p.m (Z w))
    (rest : ∀ u, Z (s.i u) = p.i (z u)) (x : R) (u : S) : C (y x) u = B x (z u) := by
  obtain ⟨v,rfl⟩ := p.onto x
  obtain ⟨w,rfl⟩ := s.onto u
  rw [left,c,pair,rest,right,b]

theorem change_form {J : LinearMap.BilinForm k V} {Q : LinearMap.BilinForm k R}
    (b : Induced p F B) (c : Induced p J Q) (N : End k V) (D : End k R) (m : k)
    (change : ∀ x y, J x y = F (x + m • N x) y) (rest : ∀ v, D (p.m v) = p.m (N v))
    (x y : R) : Q x y = B (x + m • D x) y := by
  obtain ⟨v,rfl⟩ := p.onto x
  obtain ⟨w,rfl⟩ := p.onto y
  rw [c,change,rest,← map_smul p.m,← map_add p.m,b]

theorem nonzero [Nontrivial R] (nd : B.Nondegenerate) : ∃ x y, B x y ≠ 0 := by
  obtain ⟨x,nx⟩ := exists_ne (0 : R)
  by_contra! h
  exact nx (nd.1 x (h x))

end LieCharTwo.PencilImage
