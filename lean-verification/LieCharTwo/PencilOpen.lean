import LieCharTwo.PencilSwitch

namespace LieCharTwo.PencilOpen

open Module Polynomial Filter

variable {k V U : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- Polynomial after raising to n, where n will be 1 or 4. -/
def Scalar (n : ℕ) (f : k → k) : Prop := ∃ p : k[X], ∀ t, f t ^ n = p.eval t

variable {n : ℕ} {f g : k → k}

theorem const (n : ℕ) (c : k) : Scalar n (fun _ => c) := ⟨C (c^n),by simp⟩

theorem param (n : ℕ) : Scalar n (fun t : k => t) := ⟨X^n,by simp⟩

theorem Scalar.mul (hf : Scalar n f) (hg : Scalar n g) : Scalar n (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,by simp [mul_pow,hp,hq]⟩

theorem Scalar.nz (hf : Scalar n f) (hn : 0 < n) (h : f 0 ≠ 0) : ∀ᶠ t in cofinite, f t ≠ 0 := by
  classical
  obtain ⟨p,hp⟩ := hf
  have ne : p ≠ 0 := by
    intro e
    have a := hp 0
    rw [e,eval_zero] at a
    exact pow_ne_zero _ h a
  apply Set.Finite.subset (p.roots.toFinset.finite_toSet)
  intro t ht
  have z : f t = 0 := not_ne_iff.mp ht
  simp [mem_roots ne,IsRoot,← hp,z,zero_pow hn.ne']

variable [CharP k 2]

theorem fourth (x y : k) : (x+y)^4 = x^4 + y^4 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,pow_mul,CharTwo.add_sq,CharTwo.add_sq]

theorem Scalar.add (hn : n = 1 ∨ n = 4) (hf : Scalar n f) (hg : Scalar n g) :
    Scalar n (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,fun t => ?_⟩
  rw [eval_add,← hp,← hq]
  rcases hn with rfl|rfl
  · simp
  · exact fourth _ _

inductive Curve (k : Type*) [Field k] (n : ℕ) {V : Type*} [AddCommGroup V] [Module k V] :
    (k → V) → Prop where
  | point (x : V) : Curve k n (fun _ => x)
  | add {x y} : Curve k n x → Curve k n y → Curve k n (fun t => x t + y t)
  | scale {a : k → k} {x} : Scalar n a → Curve k n x → Curve k n (fun t => a t • x t)

variable {x y : k → V}

omit [CharP k 2] in
theorem Curve.map (h : Curve k n x) (A : V →ₗ[k] U) : Curve k n (fun t => A (x t)) := by
  induction h with
  | point => exact .point _
  | add _ _ u v => simp only [map_add]; exact .add u v
  | scale a _ u => simp only [map_smul]; exact .scale a u

theorem Curve.eval (h : Curve k n x) (hn : n = 1 ∨ n = 4) (A : V →ₗ[k] k) :
    Scalar n (fun t => A (x t)) := by
  induction h with
  | point => exact const _ _
  | add _ _ u v => simp only [map_add]; exact Scalar.add hn u v
  | scale a _ u => simp only [map_smul,smul_eq_mul]; exact a.mul u

theorem bilinear (hx : Curve k 4 x) (hy : Curve k 4 y) (B : LinearMap.BilinForm k V) :
    Scalar 4 (fun t => B (x t) (y t)) := by
  induction hx with
  | point => exact hy.eval (.inr rfl) _
  | add _ _ u v => simp only [map_add,LinearMap.add_apply]; exact Scalar.add (.inr rfl) u v
  | scale a _ u => simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; exact a.mul u

theorem quadratic (hx : Curve k 4 x) (q : V → k) (B : LinearMap.BilinForm k V)
    (polar : ∀ a b, q (a+b) = q a + q b + B a b) (hom : ∀ c : k, ∀ a, q (c • a) = c^2 * q a) :
    Scalar 4 (fun t => q (x t)) := by
  induction hx with
  | point => exact const _ _
  | add a b u v =>
    simp only [polar]
    exact Scalar.add (.inr rfl) (Scalar.add (.inr rfl) u v) (bilinear a b _)
  | scale a _ u => simp only [hom,sq]; exact (a.mul a).mul u

omit [CharP k 2] in
theorem affine (hx : Curve k n x) (A B : End k V) :
    Curve k n (fun t => (A + t^2 • B) (x t)) := by
  simp only [LinearMap.add_apply,LinearMap.smul_apply,sq]
  exact .add (hx.map A) (.scale ((param n).mul (param n)) (hx.map B))

omit [CharP k 2] in
theorem power (A B : End k V) (x : V) (m : ℕ) : Curve k 1 (fun t => ((A + t^2 • B)^m) x) := by
  induction m with
  | zero => simp only [pow_zero,one_apply_eq_self]; exact .point x
  | succ m ih => simp only [pow_succ' (_ : End k V) m,mul_apply_eq_comp]; exact affine ih A B

omit [CharP k 2] in
theorem cubic (A B : End k V) (x : V) (hf : Scalar 4 f) (m : ℕ) :
    Curve k 4 (fun t => ((A + t^2 • B + f t • (1 : End k V))^m) x) := by
  induction m with
  | zero => simp only [pow_zero,one_apply_eq_self]; exact .point x
  | succ m ih =>
    simp only [pow_succ' (_ : End k V) m,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self]
    exact .add (affine ih A B) (.scale hf ih)

theorem regular [FiniteDimensional k V] (F G : LinearMap.BilinForm k V) (nd : F.Nondegenerate) :
    ∀ᶠ t : k in cofinite, ∀ x : V, (∀ y, F x y + t^2 * G x y = 0) → x = 0 := by
  let B : End k V := (F.toDual nd).symm.toLinearMap.comp G
  have inj : Function.Injective (fun t : k => (t^2)⁻¹) := by
    intro a b h
    have e : a^2 = b^2 := inv_injective h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun e => e.trans (PencilTable.minus b))
  have finite := (End.finite_hasEigenvalue B).preimage inj.injOn
  have avoid : ∀ᶠ t : k in cofinite, ¬B.HasEigenvalue (t^2)⁻¹ := finite.compl_mem_cofinite
  filter_upwards [avoid,eventually_cofinite_ne 0] with t ht nt x hx
  by_contra nx
  apply ht
  apply End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,nx⟩
  apply LinearMap.ker_eq_bot.mp nd.ker_eq_bot
  ext y
  have a : F (B x) y = G x y := DFunLike.congr_fun ((F.toDual nd).apply_symm_apply (G x)) y
  rw [a,map_smul,LinearMap.smul_apply,smul_eq_mul,← PencilTable.minus (F x y),
    neg_eq_of_add_eq_zero_right (hx y),inv_mul_cancel_left₀ (pow_ne_zero 2 nt)]

end LieCharTwo.PencilOpen
