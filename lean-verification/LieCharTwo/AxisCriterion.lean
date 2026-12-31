import LieCharTwo.SectionRadical

namespace LieCharTwo.AxisCriterion

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SectionRadical

variable {k Q : Type*} [Field k] [CharP k 2] [LieRing Q] [LieAlgebra k Q]
  {W : I → Submodule k Q} (G : Grading W) {i j l : I}

def Pencil (N : End k (W i)) :=
  ∃ (j l : I) (d c : k), PencilLabels.Free i j l ∧ c ≠ 0 ∧
    (form W G.χ i j).Nondegenerate ∧
    ∀ x y, form W G.χ i l x y = d * form W G.χ i j x y + c * form W G.χ i j (N x) y

variable (N : End k (W i)) (nil : ∀ x, N (N x) = 0) (p : Pencil G N)

include p nil in
theorem forward (x : W i) (h : Thin (W i) x) : N x = 0 := by
  obtain ⟨j,l,d,c,g,n,nd,r⟩ := p
  obtain ⟨v,e⟩ := h
  by_cases z : G.χ j v = 0
  · have t : x = 0 := by
      apply nd.1
      intro y
      obtain ⟨s,a⟩ := e y y.property
      change G.χ j ⁅(x : Q),(y : Q)⁆ = 0
      rw [a,map_smul,z,smul_zero]
    rw [t,map_zero]
  let b := (G.χ l v / G.χ j v - d) / c
  have t : N x = b • x := by
    apply ker_eq_bot.mp nd.ker_eq_bot
    ext y
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    have w := r x y
    have q : form W G.χ i l x y = (G.χ l v / G.χ j v) * form W G.χ i j x y := by
      obtain ⟨s,a⟩ := e y y.property
      change G.χ l ⁅(x : Q),(y : Q)⁆ = _ * G.χ j ⁅(x : Q),(y : Q)⁆
      rw [a,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,div_mul_cancel₀ _ z]
    apply mul_left_cancel₀ n
    unfold b
    rw [← mul_assoc c,mul_div_cancel₀ _ n,sub_mul,← q]
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans w.symm))
  have a := nil x
  rw [t,map_smul] at a
  rcases smul_eq_zero.mp a with u|u
  · rw [t,u,zero_smul]
  exact u

include p in
theorem reverse (x : W i) (h : N x = 0) : Thin (W i) x := by
  obtain ⟨j,l,d,c,g,n,nd,r⟩ := p
  by_cases z : x = 0
  · subst x; exact ⟨0,fun _ _ => ⟨0,by simp⟩⟩
  obtain ⟨y,e⟩ := CentralWitness.dual _ nd x z
  have w (a : W i) : G.χ l ⁅(x : Q),(a : Q)⁆ = d * G.χ j ⁅(x : Q),(a : Q)⁆ := by
    have q := r x a
    rw [h,map_zero,LinearMap.zero_apply,mul_zero,add_zero] at q
    exact q
  change G.χ j ⁅(x : Q),(y : Q)⁆ = 1 at e
  refine ⟨⁅(x : Q),(y : Q)⁆,fun v m => ⟨G.χ j ⁅(x : Q),v⁆,?_⟩⟩
  apply CentralLocal.sep G g (PencilSwitch.same G x.property m)
    ((W 0).smul_mem _ (PencilSwitch.same G x.property y.property))
  · rw [map_smul,PencilSwitch.diag G x.property y.property,smul_zero,PencilSwitch.diag G x.property m]
  · rw [map_smul,e,smul_eq_mul,mul_one]
  rw [map_smul,w y,e,mul_one,smul_eq_mul,mul_comm]
  exact w ⟨v,m⟩

end LieCharTwo.AxisCriterion
