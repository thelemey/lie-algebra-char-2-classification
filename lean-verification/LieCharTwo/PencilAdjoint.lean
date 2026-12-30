import LieCharTwo.PencilElimination

namespace LieCharTwo.PencilAdjoint

open Module PencilElimination

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  {D T U : End k V} {m : k}

/-- Write out adjunction without assuming an involution on the full endomorphism ring. -/
theorem transfer (d : ∀ x, D (D x) = 0) (u : ∀ x, D (U x) = U (D x) + x)
    (B : LinearMap.BilinForm k V) (sd : ∀ x y, B (D x) y = B x (D y))
    (su : ∀ x y, B (U x + m • D (U x)) y = B (x + m • D x) (U y)) (x y : V) :
    B (U x) y = B x (U y + m • y + m^2 • D y) := by
  let G : End k V := 1 + m • D
  have self (v w : V) : B (G v) w = B v (G w) := by
    simp only [G,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,sd]
  have inv (v : V) : G (G v) = v := by
    change v + m • D v + m • D (v + m • D v) = v
    rw [map_add,map_smul,d,smul_zero,add_zero,add_assoc,twice (k := k),add_zero]
  have eq (v : V) : G (U (G v)) = U v + m • v + m^2 • D v := by
    change U (v + m • D v) + m • D (U (v + m • D v)) = _
    rw [u,map_add,map_smul,map_add,map_smul,d,smul_zero,add_zero]
    linear_combination (norm := module) twice (k := k) (m • U (D v))
  rw [← eq,← self]
  have h : B (G (U x)) (G y) = B (G x) (U (G y)) := su x (G y)
  rwa [self,inv] at h

/-- Note 207, (10). A single nonzero value of the first form is enough. -/
theorem obstruction (d : ∀ x, D (D x) = 0) (t : ∀ x, D (T x) = T (D x) + x)
    (u : ∀ x, D (U x) = U (D x) + x) (nz : m ≠ 0)
    (B : LinearMap.BilinForm k V) (ne : ∃ x y, B x y ≠ 0)
    (sd : ∀ x y, B (D x) y = B x (D y)) (st : ∀ x y, B (T x) y = B x (T y))
    (su : ∀ x y, B (U x + m • D (U x)) y = B (x + m • D x) (U y))
    (sc : ∃ s : k, ∀ x, U (T x) - T (U x) = s • x) : False := by
  obtain ⟨s,h⟩ := sc
  obtain ⟨x,y,xy⟩ := ne
  have p := congrArg (fun z => B z y) (h x)
  have q := congrArg (B x) (h y)
  change B (U (T x) - T (U x)) y = B (s • x) y at p
  rw [map_sub,LinearMap.sub_apply,transfer d u B sd su,st,st,transfer d u B sd su,t] at p
  simp only [map_add,map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul] at p q
  have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  apply mul_ne_zero (pow_ne_zero 2 nz) xy
  linear_combination -p - q - s*B x y*ch

end LieCharTwo.PencilAdjoint
