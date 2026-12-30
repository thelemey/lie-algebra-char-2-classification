import Mathlib

namespace LieCharTwo.Corrections

open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

abbrev C2 (K M : Type*) [Field K] [AddCommGroup M] [Module K M] := M →ₗ[K] M →ₗ[K] M

/-- The order of the two arguments matters before symmetrizing. -/
def insertions : C2 k V →ₗ[k] C2 k V →ₗ[k] V → V → V → V :=
  LinearMap.mk₂ k (fun A B x y z => A (B x y) z + A (B y z) x + A (B z x) y)
    (by intros; funext x y z; simp; abel)
    (by intros; funext x y z; simp [smul_add])
    (by intros; funext x y z; simp; abel)
    (by intros; funext x y z; simp [smul_add])

variable (μ : C2 k V)

def d2 : C2 k V →ₗ[k] V → V → V → V := insertions μ + insertions.flip μ

def d1 : End k V →ₗ[k] C2 k V where
  toFun f := LinearMap.mk₂ k (fun x y => μ (f x) y + μ x (f y) - f (μ x y))
    (by intros; simp; abel) (by intros; simp [smul_add,smul_sub])
    (by intros; simp; abel) (by intros; simp [smul_add,smul_sub])
  map_add' f g := by ext x y; simp; abel
  map_smul' c f := by ext x y; simp [smul_add,smul_sub]

theorem d1_apply (f : End k V) (x y : V) : d1 μ f x y = μ (f x) y + μ x (f y) - f (μ x y) := rfl

theorem cyclic (A B : C2 k V) (x y z : V) : insertions A B x y z =
    A (B x y) z + A (B y z) x + A (B z x) y := rfl

theorem d2_apply (C : C2 k V) : d2 μ C = insertions μ C + insertions C μ := rfl

theorem complex (jac : insertions μ μ = 0) : range (d1 μ) ≤ ker (d2 μ) := by
  rintro _ ⟨f,rfl⟩
  rw [mem_ker,d2_apply]
  funext x y z
  have j (u v w : V) : insertions μ μ u v w = 0 := by rw [jac]; rfl
  calc
    _ = insertions μ μ (f x) y z + insertions μ μ x (f y) z + insertions μ μ x y (f z) -
        f (insertions μ μ x y z) := by
      simp only [Pi.add_apply,cyclic,d1_apply,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
      abel
    _ = _ := by rw [j,j,j,j,map_zero]; simp

variable [CharP k 2]

theorem first (f : End k V) (x y : V) : d1 μ f x y = μ (f x) y + μ x (f y) + f (μ x y) := by
  have e (w : V) : -w = w := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  rw [d1_apply,sub_eq_add_neg,e]

omit [CharP k 2] in
theorem alternating (alt : ∀ x, μ x x = 0) (f : End k V) (x : V) : d1 μ f x x = 0 := by
  have h := alt (f x + x)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
  rw [d1_apply,alt,map_zero,sub_zero,add_comm]; exact h

omit [CharP k 2] in
theorem skew (alt : ∀ x, μ x x = 0) (x y : V) : μ y x = -μ x y := by
  have h := alt (x+y)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

omit [CharP k 2] in
theorem toral (alt : ∀ x, μ x x = 0) (C : C2 k V) (ac : ∀ x, C x x = 0)
    (t x y : V) (van : ∀ w, C t w = 0) (a b : k)
    (hx : μ t x = a • x) (hy : μ t y = b • y) (hc : μ t (C x y) = (a+b) • C x y) :
    d2 μ C t x y = 0 := by
  rw [d2_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,cyclic,cyclic,van,skew C ac t y,van,
    skew μ alt t (C x y),hc,hx,skew μ alt t y,hy,skew C ac t (μ x y),van]
  simp only [map_zero,LinearMap.zero_apply,neg_zero,zero_add,add_zero,map_neg,LinearMap.neg_apply,map_smul,
    LinearMap.smul_apply,skew C ac x y,smul_neg,neg_neg,add_smul]
  abel

end LieCharTwo.Corrections
