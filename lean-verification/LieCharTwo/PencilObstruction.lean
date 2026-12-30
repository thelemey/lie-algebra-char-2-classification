import Mathlib

namespace LieCharTwo.PencilObstruction

open Module

variable {k V W : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Note 207, §4. The correction terms use two commuting square-zero operators. -/
structure Corrections (D P : End k V) : Prop where
  d : ∀ x, D (D x) = 0
  p : ∀ x, P (P x) = 0
  comm : ∀ x, D (P x) = P (D x)

def affine (D P : End k V) (a b c : k) : End k V := a • 1 + b • D + c • P

variable {D P : End k V}

omit [CharP k 2] in
theorem commute (h : Corrections D P) (a b c r s t : k) (x : V) :
    affine D P a b c (affine D P r s t x) = affine D P r s t (affine D P a b c x) := by
  simp only [affine,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,h.comm]
  module

theorem scalar (h : Corrections D P) (a b c : k) (x : V) :
    affine D P a b c (affine D P a b c x) = a^2 • x := by
  simp only [affine,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,
    h.comm,h.d,h.p,smul_zero]
  have t (v : V) : v + v = 0 := by
    rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  linear_combination (norm := module) t ((a*b) • D x + (a*c) • P x + (b*c) • P (D x))

/-- The nonzero intertwiner detects the two scalar parts by squaring just once. -/
theorem match_scalars {Z : V →ₗ[k] W} (nz : Z ≠ 0) (A : End k V) (B : End k W) (a b : k)
    (sa : ∀ x, A (A x) = a^2 • x) (sb : ∀ x, B (B x) = b^2 • x)
    (eq : ∀ x, Z (A x) = B (Z x)) : a = b := by
  obtain ⟨x,hx⟩ : ∃ x, Z x ≠ 0 := by by_contra! h; exact nz (by ext; simp [h])
  have e : a^2 = b^2 := by
    apply smul_left_injective k hx
    change a^2 • Z x = b^2 • Z x
    rw [← map_smul,← sa,eq,eq,sb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with g|g
  · exact g
  rwa [neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero b)] at g

omit [CharP k 2] in
theorem product (A B : End k V) (a b q : k)
    (sa : ∀ x, A (A x) = a^2 • x) (sb : ∀ x, B (B x) = b^2 • x)
    (comm : ∀ x, A (B x) = B (A x)) (x : V) :
    (q • (A*B)) ((q • (A*B)) x) = (a*b*q)^2 • x := by
  simp only [LinearMap.smul_apply,mul_apply_eq_comp,map_smul,← comm (B x),sb,sa,smul_smul]
  module

variable {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- The two neighboring weights. Y exchanges them and transports D to D+P. -/
structure Side (k V V' : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] where
  Y : V →ₗ[k] V'
  back : V' →ₗ[k] V
  q : k
  square : ∀ x, back (Y x) = q • x
  D : End k V
  P : End k V
  D' : End k V'
  P' : End k V'
  rel : Corrections D P
  move : ∀ x, D' (Y x) = Y (D x + P x)
  fixed : ∀ x, P' (Y x) = Y (P x)

omit [CharP k 2] in
theorem transport (S : Side k V V') (a b c : k) (x : V) :
    affine S.D' S.P' a b c (S.Y x) = S.Y (affine S.D S.P a b (b+c) x) := by
  simp only [affine,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,S.move,S.fixed]
  module

/-- Apply the corrected Jacobi relation (4) at i and i+j, with the same y,z.
No division by the intertwiner Z and no diagonalizability hypothesis. -/
theorem twice (S : Side k V V') (R : Side k W W') (Z : V →ₗ[k] W) (Z' : V' →ₗ[k] W')
    (nz : Z ≠ 0) (a b c d e f g h l m n r : k)
    (first : ∀ x, Z' (S.Y (affine S.D S.P a b c x)) = affine R.D' R.P' d e f (R.Y (Z x)))
    (second : ∀ x, Z (S.back (affine S.D' S.P' g h l x)) = affine R.D R.P m n r (R.back (Z' x))) :
    g*a*S.q = m*d*R.q := by
  apply match_scalars nz _ _ _ _
    (product _ _ g a S.q (scalar S.rel g h (h+l)) (scalar S.rel a b c) (commute S.rel _ _ _ _ _ _))
    (product _ _ m d R.q (scalar R.rel m n r) (scalar R.rel d e (e+f)) (commute R.rel _ _ _ _ _ _))
  intro x
  have t := second (S.Y (affine S.D S.P a b c x))
  rw [first,transport,transport,S.square,R.square,map_smul] at t
  simpa only [LinearMap.smul_apply,mul_apply_eq_comp,map_smul] using t

def alpha (a b c : k) := c / (a * (b+c) * (a+b))
/-- The value as printed in Note 207 (3). See PencilEdges.wrong_coefficient. -/
def eta (a b c : k) := c / (b * (b+c) * (a+b))

omit [CharP k 2] in
theorem ratio {a b c x y : k} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ab : a+b ≠ 0) (bc : b+c ≠ 0) (abc : a+(b+c) ≠ 0) (bcc : b+c+c ≠ 0)
    (e : alpha a (b+c) c * alpha a b c * x = eta a (b+c) c * eta a b c * y) :
    a^2*y = b*(b+c)*x := by
  unfold alpha eta at e
  field_simp at e
  linear_combination -e

theorem contradiction {a b c x y z : k} (na : a ≠ 0) (ab : a+b ≠ 0) (nx : x ≠ 0)
    (one : a^2*y = b*(b+c)*x) (two : a^2*z = b*(b+c+a)*x) (add : y+z = x) : False := by
  have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  apply mul_ne_zero (mul_ne_zero na ab) nx
  linear_combination one + two - a^2 * add + b*(a+b+c)*x*ch

/-- Conditional contradiction using the printed eta. The actual path sums are compatible,
as proved by PencilCoefficients.compatible and PencilEdges.consistent. -/
theorem exclude {a b c x y z : k} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ab : a+b ≠ 0) (ac : a+c ≠ 0) (bc : b+c ≠ 0) (abc : a+(b+c) ≠ 0)
    (nx : x ≠ 0) (add : y+z = x)
    (one : alpha a (b+c) c * alpha a b c * x = eta a (b+c) c * eta a b c * y)
    (two : alpha a (b+(c+a)) (c+a) * alpha a b (c+a) * x =
      eta a (b+(c+a)) (c+a) * eta a b (c+a) * z) : False := by
  have t (r s : k) : r+s+s = r := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have t' : a+(b+(c+a)) = b+c := by rw [← add_assoc b,add_comm a, t]
  apply contradiction na ab nx (ratio na nb nc ab bc abc (by rwa [t]) one) _ add
  rw [add_assoc b c a]
  exact ratio na nb (by rwa [add_comm]) ab (by rwa [← add_assoc,add_comm _ a])
    (by rwa [t']) (by rwa [t]) two

end LieCharTwo.PencilObstruction
