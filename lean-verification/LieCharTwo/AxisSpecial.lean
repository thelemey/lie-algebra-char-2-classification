import LieCharTwo.AxisPairs
import LieCharTwo.SectionRoot

namespace LieCharTwo.AxisSpecial

open Module LinearMap SectionWeights FullEight SwitchAxis

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} (p : Data T) {i a : Index n} (u : Axis T i) {x y : L}

variable [IsAlgClosed k]

include p in
theorem realize (m : x ∈ T.X i) (d : x ≠ 0) : ∃ u : Axis T i, u.v = x := by
  obtain ⟨q,f,g⟩ := SectionCentral.diagonalize T _ (p.self _ (Frame.square_central m))
  simp only [square_apply,ad_apply] at g
  have b := g i x m
  rw [lie_self,lie_zero] at b
  have z := (smul_eq_zero.mp b.symm).resolve_right d
  obtain ⟨P⟩ := SwitchCurve.exists_path q f
  obtain ⟨t,w⟩ := P.surj 1
  have e (j) : 1 + P.c j t ≠ 0 := by
    intro h
    have r : P.c j t = 1 := (neg_eq_of_add_eq_zero_right h).symm.trans (PencilTable.minus 1)
    have l := P.eq j t
    rw [r,w,one_pow,one_mul,PencilElimination.twice (k := k)] at l
    rw [P.fixed j l.symm] at r
    exact zero_ne_one r
  obtain ⟨u,v,_⟩ := SwitchFamily.make x m P z g t e
  exact ⟨u,by rw [v,w,one_smul]⟩

open SectionRoot SectionRadical

include p in
theorem choose {v : L} {D : End k (T.X i)} (nv : v ≠ 0) (r : Rule T i v D) :
    ∃ u : Axis T i, ∀ x : T.X i, Thin (T.X i) x →
      ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0 := by
  obtain ⟨_,_,e,_,z,f,n,g⟩ := r
  have a : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact n (LinearMap.ext h)
  obtain ⟨x,hx⟩ := a
  have nz : (z : L) ≠ 0 := by
    intro q
    have t := (g x).1
    rw [q,zero_lie] at t
    exact smul_ne_zero hx nv t.symm
  obtain ⟨u,h⟩ := realize p z.property nz
  refine ⟨u,fun x m y => ?_⟩
  rw [value u x.property,u.fixed,add_zero,one_smul,h]
  exact ((g ⟨x,(e x).mp m⟩).2 y).2

end LieCharTwo.AxisSpecial
