import LieCharTwo.SwitchCurve
import LieCharTwo.SectionCentral
import LieCharTwo.SectionWeights

namespace LieCharTwo.SwitchSquare

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} (p : Data T) {i a : Index n} (u : i ≠ 0) (v : a ≠ 0) (e : i ≠ a)

include p u v e in
theorem nonzero : ∃ w ∈ T.X i, ∃ z ∈ T.X a, ⁅w,⁅w,z⁆⁆ ≠ 0 := by
  obtain ⟨x,m,n⟩ := FullEight.nonzero p u
  obtain ⟨y,l,c,nc,g⟩ := p.pairs i a u v e x m n
  obtain ⟨z,t,r⟩ := FullEight.nonzero p v
  by_contra! h
  have b := DFunLike.congr_fun (Frame.sq_ad (k := k) x y) z
  simp only [LieDerivation.add_apply,square_apply,ad_apply,h _ ((T.X i).add_mem m l) _ t,
    h _ m _ t,h _ l _ t,g _ t,zero_add] at b
  exact smul_ne_zero nc r b.symm

include p u v e in
theorem path [IsAlgClosed k] :
    ∃ w ∈ T.X i, ∃ q : Index n → k, q i = 0 ∧
      (∀ j, ∀ x ∈ T.X j, ⁅w,⁅w,x⁆⁆ = q j • x) ∧
      ∃ P : SwitchCurve.Path q, ∃ t, P.u t = 0 ∧ P.c a t = 1 := by
  obtain ⟨w,m,z,t,b⟩ := nonzero p u v e
  have nw : w ≠ 0 := fun h => b (by rw [h,zero_lie])
  obtain ⟨q,f,d⟩ := SectionCentral.diagonalize T _ (p.self _ (Frame.square_central m))
  simp only [square_apply,ad_apply] at d
  have ni := d i w m
  rw [lie_self,lie_zero] at ni
  have na : q a ≠ 0 := fun h => b (by rw [d _ _ t,h,zero_smul])
  exact ⟨w,m,q,(smul_eq_zero.mp ni.symm).resolve_right nw,d,SwitchCurve.switch q f na⟩

end LieCharTwo.SwitchSquare
