import LieCharTwo.SectionActive

namespace LieCharTwo.SectionRadical

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination LinearMap

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {S : Frame k L 3} (G : Grading S.X) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal S.X) {i j l : I}

def Thin (X : Submodule k L) (x : L) := ∃ v : L, ∀ y ∈ X, ∃ t : k, ⁅x,y⁆ = t • v

variable (g : PencilLabels.Free i j l)

include g in
theorem eigen (x : S.X i) (m : Thin (S.X i) x) : mainOp p i x = 0 := by
  obtain ⟨v,e⟩ := m
  have ij := first g
  by_cases z : G.χ j v = 0
  · have a : x = 0 := by
      apply (h _ _ ij).1
      intro y
      obtain ⟨t,b⟩ := e y y.property
      change G.χ j ⁅(x : L),(y : L)⁆ = 0
      rw [b,map_smul,z,smul_zero]
    rw [a,map_zero]
  let c := p.β i j ^ 2 * (G.χ l v / G.χ j v) + p.β i j * p.β i l
  have q : mainOp p i x = c • x := by
    apply ker_eq_bot.mp (h _ _ ij).ker_eq_bot
    ext y
    have t := PencilNormal.read p ij l x y
    rw [PencilZero.unique G h p g] at t
    change G.χ j ⁅(mainOp p i x : L),(y : L)⁆ = p.β i j ^ 2 * G.χ l ⁅(x : L),(y : L)⁆ +
      p.β i j * p.β i l * G.χ j ⁅(x : L),(y : L)⁆ at t
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    change G.χ j ⁅(mainOp p i x : L),(y : L)⁆ = c * G.χ j ⁅(x : L),(y : L)⁆
    obtain ⟨d,r⟩ := e y y.property
    rw [t,r,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold c
    field_simp <;> ring
  have t := note207 G h p g
  rw [PencilZero.unique G h p g] at t
  have d : mainOp p i (mainOp p i x) = 0 := DFunLike.congr_fun t x
  rw [q,map_smul] at d
  rcases smul_eq_zero.mp d with w|w
  · rw [q,w,zero_smul]
  exact w

include g in
theorem iff_ker (r : Note208.Result G h p) (x : S.X i) :
    Thin (S.X i) x ↔ x ∈ ker (mainOp p i) := by
  obtain ⟨_,_,_,v,_,_,_,_,b⟩ := r _ _ _ g
  exact ⟨eigen G h p g x,fun m => ⟨v,fun y l => ⟨_,(b x m).1 ⟨y,l⟩⟩⟩⟩

end LieCharTwo.SectionRadical
