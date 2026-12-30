import LieCharTwo.PencilAdjoint

namespace LieCharTwo.PencilEvaluations

open Module PencilElimination

variable {k V A B L R W : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup L] [Module k L]
  [AddCommGroup R] [Module k R] [AddCommGroup W] [Module k W]

/-- Two paths from V to W, through L and R respectively. -/
structure Paths (k V A B L R W : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup L] [Module k L] [AddCommGroup R] [Module k R]
    [AddCommGroup W] [Module k W] where
  Y : A →ₗ[k] V →ₗ[k] L
  Z : B →ₗ[k] V →ₗ[k] R
  Y₂ : A →ₗ[k] R →ₗ[k] W
  Z₂ : B →ₗ[k] L →ₗ[k] W
  D : End k V
  dy : End k A
  dz : End k B

variable (p : Paths k V A B L R W) {h j a b c e : k}

/-- Note 207, equation (6), prior to specializing either input. -/
def Identity (h j a b c e : k) : Prop := ∀ y z x,
    p.Z₂ z (p.Y y (H p.D h x)) + a • p.Z₂ z (p.Y (p.dy y) x) + b • p.Z₂ (p.dz z) (p.Y y x) =
    p.Y₂ y (p.Z z (H p.D j x)) + c • p.Y₂ y (p.Z (p.dz z) x) + e • p.Y₂ (p.dy y) (p.Z z x)

/-- The order of the four substitutions is (dy,dz), (dy,z), (y,dz), (y,z). -/
theorem four (eq : Identity p h j a b c e) (nh : h ≠ 0) (nj : j ≠ 0)
    (d : ∀ x, p.D (p.D x) = 0) (y : A) (z : B) (hy : p.dy (p.dy y) = 0) (hz : p.dz (p.dz z) = 0)
    (iy : Function.Injective (p.Y (p.dy y))) (iz : Function.Injective (p.Z₂ (p.dz z)))
    (T U : End k V) (yt : ∀ x, p.Y (p.dy y) (T x) = p.Y y x) (zu : ∀ x, p.Z (p.dz z) (U x) = p.Z z x)
    (t : ∀ x, p.D (T x) = T (p.D x) + x) (u : ∀ x, p.D (U x) = U (p.D x) + x) :
    ∃ s : k, ∀ x, U (T x) - T (U x) = s • x := by
  apply eliminate d t u nh nj a b c e ((p.Z₂ (p.dz z)).comp (p.Y (p.dy y)))
    ((p.Y₂ (p.dy y)).comp (p.Z (p.dz z))) ((p.Z₂ z).comp (p.Y (p.dy y)))
    ((p.Y₂ y).comp (p.Z (p.dz z))) (iz.comp iy)
  · intro x
    simpa only [hy,hz,map_zero,LinearMap.zero_apply,smul_zero,add_zero,LinearMap.comp_apply]
      using eq (p.dy y) (p.dz z) x
  · intro x
    simpa only [hy,map_zero,LinearMap.zero_apply,smul_zero,add_zero,LinearMap.comp_apply,zu]
      using eq (p.dy y) z x
  · intro x
    simpa only [hz,map_zero,LinearMap.zero_apply,smul_zero,add_zero,LinearMap.comp_apply,yt]
      using (eq y (p.dz z) x).symm
  · intro x
    simpa only [LinearMap.comp_apply,yt,zu] using eq y z x

/-- One edge. Y and J act by y and dy, with the reverse maps on the adjacent weight. -/
structure Edge (D : End k V) (Y J : V →ₗ[k] L) (F : LinearMap.BilinForm k V) where
  back : L →ₗ[k] V
  rev : L →ₗ[k] V
  other : End k L
  form : LinearMap.BilinForm k L
  q : k
  nz : q ≠ 0
  backJ : ∀ x, back (J x) = q • x
  Jback : ∀ x, J (back x) = q • x
  rule : ∀ x, other (Y x) = Y (D x) + J x
  fixed : ∀ x, other (J x) = J (D x)
  comm : ∀ x, back (Y x) = rev (J x)
  adj : ∀ x v, form (Y x) v = F x (rev v)
  adjJ : ∀ v x, F (back v) x = form v (J x)

omit [CharP k 2] in
theorem lift {D : End k V} {Y J : V →ₗ[k] L} {F : LinearMap.BilinForm k V}
    (r : Edge D Y J F) : Function.Injective J ∧ ∃ T : End k V,
      (∀ x, J (T x) = Y x) ∧ (∀ x, D (T x) = T (D x) + x) ∧ ∀ x y, F (T x) y = F x (T y) := by
  have inj : Function.Injective J := by
    intro x y he
    apply smul_right_injective V r.nz
    change r.q • x = r.q • y
    rw [← r.backJ,← r.backJ,he]
  let T := r.q⁻¹ • (r.back.comp Y)
  have jt (x) : J (T x) = Y x := by
    rw [show T x = r.q⁻¹ • r.back (Y x) from rfl,map_smul,r.Jback,inv_smul_smul₀ r.nz]
  refine ⟨inj,T,jt,?_,?_⟩
  · intro x
    apply inj
    rw [← r.fixed,jt,r.rule,map_add,jt]
  · intro x y
    change F (r.q⁻¹ • r.back (Y x)) y = F x (r.q⁻¹ • r.back (Y y))
    rw [map_smul,LinearMap.smul_apply,map_smul,r.adjJ,r.adj,← r.comm]

/-- Rank-four contradiction with no a priori commutation of the two quotients. -/
theorem impossible (eq : Identity p h j a b c e) (nh : h ≠ 0) (nj : j ≠ 0)
    (d : ∀ x, p.D (p.D x) = 0) (y : A) (z : B) (hy : p.dy (p.dy y) = 0) (hz : p.dz (p.dz z) = 0)
    (iz : Function.Injective (p.Z₂ (p.dz z))) {m : k} (nz : m ≠ 0)
    (F G : LinearMap.BilinForm k V) (ne : ∃ x v, F x v ≠ 0)
    (sd : ∀ x v, F (p.D x) v = F x (p.D v)) (fg : ∀ x v, G x v = F (x + m • p.D x) v)
    (r : Edge p.D (p.Y y) (p.Y (p.dy y)) F) (s : Edge p.D (p.Z z) (p.Z (p.dz z)) G) : False := by
  obtain ⟨iy,T,yt,t,st⟩ := lift r
  obtain ⟨_,U,zu,u,su⟩ := lift s
  apply PencilAdjoint.obstruction d t u nz F ne sd st _
    (four p eq nh nj d y z hy hz iy iz T U yt zu t u)
  intro x v
  rw [← fg,← fg,su]

end LieCharTwo.PencilEvaluations
