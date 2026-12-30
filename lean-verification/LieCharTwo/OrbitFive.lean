import LieCharTwo.PolarLine
import LieCharTwo.SpecialVector
import LieCharTwo.PencilIsotropic

namespace LieCharTwo.OrbitFive

open Module FirstPolar Transvections FiveCoordinates

variable {k E H : Type*} [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup E] [Module k E]
  [FiniteDimensional k E] (B : LinearMap.BilinForm k E) (nd : B.Nondegenerate)
  (sym : ∀ u v, B u v = B v u) (alt : B.IsAlt)

omit [CharP k 2] in
theorem solve (a b : k) (n : b ≠ 0) : ∃ r : k, r*b + r^2*a = 1 := by
  by_cases z : a = 0
  · exact ⟨b⁻¹,by rw [z,mul_zero,add_zero,inv_mul_cancel₀ n]⟩
  obtain ⟨r,h⟩ := PencilIsotropic.root z b (-1)
  exact ⟨r,by linear_combination h⟩

/- One transvection and a scalar suffice. -/
include nd sym in
theorem match_forms (D F : LinearMap.BilinForm k E) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ∀ u v, pol (diag D) u v = a * B u v) (q : ∀ u v, pol (diag F) u v = b * B u v) :
    ∃ w r c, c ≠ (0 : k) ∧ ∀ x, diag D (move B w r x) = c^2 * diag F x := by
  let d := a / b
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 2)
  let g := fun x => d * diag F x - diag D x
  have add (u v) : g (u+v) = g u + g v := by
    have t : d * pol (diag F) u v = pol (diag D) u v := by
      rw [q,p,← mul_assoc,div_mul_cancel₀ _ hb]
    unfold pol at t
    unfold g
    linear_combination t
  have scale (t : k) (x : E) : g (t • x) = t^2 * g x := by
    simp only [g,diag,map_smul,LinearMap.smul_apply,smul_eq_mul]; ring
  obtain ⟨f,e⟩ := SpecialVector.root g add scale
  let w := (B.toDual nd).symm f
  have eq (z : E) : B w z = f z := DFunLike.congr_fun ((B.toDual nd).apply_symm_apply f) z
  obtain ⟨r,t⟩ := solve (diag D w) a ha
  refine ⟨w,r,c,fun z => div_ne_zero ha hb (show d = 0 by rw [← hc,z,zero_pow (by decide : 2 ≠ 0)]),fun x => ?_⟩
  rw [expand B,p,sym x w,hc,eq]
  have s := e x
  unfold g at s
  linear_combination s + (f x)^2 * t

variable [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  (Q : H →ₗ[k] E → k) (stable : ∀ q ∈ LinearMap.range Q, ∀ w r, q ∘ move B w r ∈ LinearMap.range Q)
  (bound : finrank k H ≤ 5) (dim : finrank k E = 4)

include nd sym alt stable bound dim in
theorem orbit {D F : LinearMap.BilinForm k E} {h g : H} (e : Q h = diag D) (f : Q g = diag F)
    {x y u v : E} (n : pol (Q h) x y ≠ 0) (m : pol (Q g) u v ≠ 0) :
    ∃ (w : E) (r c : k), c ≠ 0 ∧ Function.Involutive (move B w r) ∧
      (∀ a b, B (move B w r a) (move B w r b) = B a b) ∧
      Q h ∘ move B w r = Q (c^2 • g) ∧ ∀ z, Q z = Q h ∘ move B w r → z = c^2 • g := by
  obtain ⟨a,ha,p⟩ := PolarLine.scalar B nd alt Q stable e n bound dim
  obtain ⟨b,hb,q⟩ := PolarLine.scalar B nd alt Q stable f m bound dim
  rw [e] at p
  rw [f] at q
  obtain ⟨w,r,c,nc,t⟩ := match_forms B nd sym D F a b ha hb p q
  have s : Q h ∘ move B w r = Q (c^2 • g) := by
    rw [map_smul,e,f]
    exact funext t
  exact ⟨w,r,c,nc,involution B alt w r,isometry B alt sym w r,s,
    fun _ hz => separate B nd Q stable e n bound dim (hz.trans s)⟩

end LieCharTwo.OrbitFive
