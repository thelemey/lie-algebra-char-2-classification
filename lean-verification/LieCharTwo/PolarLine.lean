import LieCharTwo.FiveCoordinates
import LieCharTwo.FourPair

namespace LieCharTwo.PolarLine

open Module FirstPolar Transvections FiveCoordinates

variable {k E H : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) (nd : B.Nondegenerate) (alt : B.IsAlt)
  {q : E → k} {x y : E} (nz : pol q x y ≠ 0)

include alt nz in
theorem fixed (w : E) (r c : k) (s : ∀ u v, pol (q ∘ move B w r) u v = c * pol q u v) :
    ∀ u v, pol q (move B w r u) (move B w r v) = pol q u v := by
  have t (u v : E) : pol q (move B w r u) (move B w r v) = c * pol q u v := by
    simpa only [pol,Function.comp_apply,map_add] using s u v
  have a := t (move B w r x) (move B w r y)
  rw [involution B alt,involution B alt,t,← mul_assoc] at a
  have e : c^2 = 1^2 := by rw [one_pow,sq]; exact mul_right_cancel₀ nz (a.symm.trans (one_mul _).symm)
  have g : c = 1 := (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun f => f.trans
    (neg_eq_of_add_eq_zero_right (twice (k := k) (1 : k))))
  exact fun u v => by rw [t,g,one_mul]

omit [CharP k 2] in
include nd in
theorem dual (v : E) (n : v ≠ 0) : ∃ u, B u v = 1 := by
  obtain ⟨w,a⟩ : ∃ w, B w v ≠ 0 := by by_contra! h; exact n (nd.2 v h)
  exact ⟨(B w v)⁻¹ • w,by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ a]⟩

variable [FiniteDimensional k E] [IsAlgClosed k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  (Q : H →ₗ[k] E → k) (stable : ∀ q ∈ LinearMap.range Q, ∀ w r, q ∘ move B w r ∈ LinearMap.range Q)
  {D : LinearMap.BilinForm k E} {h : H} (e : Q h = diag D)
  (n : pol (Q h) x y ≠ 0) (bound : finrank k H ≤ 5) (dim : finrank k E = 4)

include nd alt stable e n bound dim in
theorem orthogonal (u v : E) (a : B u v = 0) : pol (Q h) u v = 0 := by
  by_cases z : u = 0
  · rw [e,FirstPolar.diagonal,z,map_zero,LinearMap.zero_apply,map_zero,add_zero]
  obtain ⟨w,g⟩ := dual B.flip nd.flip u z
  change B u w = 1 at g
  obtain ⟨s,r⟩ := stable (Q h) (LinearMap.mem_range_self Q h) u 1
  obtain ⟨c,m⟩ := proportional B nd Q stable e n bound dim s
  rw [r] at m
  have t := fixed B alt n u 1 c m w v
  rw [Transvections.apply,Transvections.apply,g,a,one_mul,one_smul,zero_mul,zero_smul,add_zero,e,
    FirstPolar.diagonal,FirstPolar.diagonal,map_add,LinearMap.add_apply,map_add] at t
  rw [e,FirstPolar.diagonal]
  exact add_left_cancel (a := D w v + D v w) (by rw [add_zero]; convert t using 1; abel)

include nd alt stable e n bound dim in
theorem scalar : ∃ c : k, c ≠ 0 ∧ ∀ u v, pol (Q h) u v = c * B u v := by
  let : Nontrivial E := finrank_pos_iff.mp (by rw [dim]; decide : 0 < finrank k E)
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  obtain ⟨u,g⟩ := dual B nd v hv
  let P := D + D.flip
  have w (a b : E) : pol (Q h) a b = P a b := by rw [e,FirstPolar.diagonal]; rfl
  have f := FourPair.factor B (dual B nd) P (fun a b t => (w a b).symm.trans
    (orthogonal B nd alt Q stable e n bound dim a b t)) g
  refine ⟨P u v,fun z => n ?_,fun a b => ?_⟩
  · rw [w,f,z,smul_zero]
  rw [w,f,smul_eq_mul,mul_comm]

end LieCharTwo.PolarLine
