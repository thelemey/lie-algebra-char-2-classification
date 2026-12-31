import LieCharTwo.PartForms

namespace LieCharTwo.MomentScale

open Module LinearMap FullEight DualAxes PlaneParity PlaneCharacter PartForms ProportionalForms

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  [LieRing R] [LieAlgebra k R]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {T' : Frame k R 3} {q : Data T'} (t : Axes q)

def Intertwines (E : alg z ≃ₗ⁅k⁆ alg t) (U : minus z ≃ₗ[k] minus t) : Prop :=
  ∀ x w, U (act z x w) = act t (E x) (U w)

variable [FiniteDimensional k L] [FiniteDimensional k R] [IsAlgClosed k]
  (E : alg z ≃ₗ⁅k⁆ alg t) (U : minus z ≃ₗ[k] minus t)

theorem upper_scale : ∃ c : k, c ≠ 0 ∧ ∀ x y, upper t (E x) (E y) = c * upper z x y := by
  letI := EvenPlane.simple z
  letI : Module.Finite k (alg z) := (inferInstance : FiniteDimensional k (plus z))
  letI : Nontrivial (alg z) := show Nontrivial (plus z) from finrank_pos_iff.mp
    (by rw [(dimensions z).1]; decide : 0 < finrank k (plus z))
  refine ProportionalForms.compare (ProportionalForms.simple (k := k) (L := alg z))
    (nd_upper z) (nd_upper t) (even_adj z) E.toLinearEquiv ?_
  intro x y w
  change upper t (E ⁅x,y⁆) (E w) = upper t (E y) (E ⁅x,w⁆)
  have l (a b : alg z) : E ⁅a,b⁆ = ⁅E a,E b⁆ := LieHom.map_lie E.toLieHom a b
  rw [l,l,even_adj]

theorem lower_scale (irr : ProportionalForms.Irreducible (fun x => act z x)) (h : Intertwines z t E U) :
    ∃ c : k, c ≠ 0 ∧ ∀ x y, lower t (U x) (U y) = c * lower z x y := by
  letI : Nontrivial (minus z) := finrank_pos_iff.mp (by rw [(dimensions z).2]; decide : 0 < finrank k (minus z))
  refine ProportionalForms.compare irr (nd_lower z) (nd_lower t) (odd_adj z) U ?_
  intro x y w
  rw [h x,h x,odd_adj]

noncomputable def scale (a : k) (n : a ≠ 0) : minus z ≃ₗ[k] minus t where
  toLinearMap := a • U.toLinearMap
  invFun v := U.symm (a⁻¹ • v)
  left_inv := by
    intro x
    change U.symm (a⁻¹ • a • U x) = x
    rw [inv_smul_smul₀ n,U.symm_apply_apply]
  right_inv := by
    intro y
    change a • U (U.symm (a⁻¹ • y)) = y
    rw [U.apply_symm_apply,smul_inv_smul₀ n]

theorem align (irr : ProportionalForms.Irreducible (fun x => act z x)) (h : Intertwines z t E U) :
    ∃ V : minus z ≃ₗ[k] minus t, Intertwines z t E V ∧
      ∀ x y, E (moment z x y) = moment t (V x) (V y) := by
  obtain ⟨c,n,r⟩ := upper_scale z t E
  obtain ⟨d,m,s⟩ := lower_scale z t E U irr h
  obtain ⟨a,g⟩ := IsAlgClosed.exists_pow_nat_eq (c/d) (by decide : 0 < 2)
  have f : a ≠ 0 := fun u => div_ne_zero n m (g.symm.trans (by rw [u]; norm_num))
  let V := scale z t U a f
  have v (x) : V x = a • U x := rfl
  have e : Intertwines z t E V := by
    intro x w
    rw [v,v,h x,map_smul]
  have b (x y) : lower t (V x) (V y) = c * lower z x y := by
    rw [v,v,map_smul,map_smul,LinearMap.smul_apply,s,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← pow_two,g,← mul_assoc,div_mul_cancel₀ _ m]
  refine ⟨V,e,fun x y => ?_⟩
  apply sub_eq_zero.mp
  apply (nd_upper t).2
  intro u
  obtain ⟨w,rfl⟩ := E.surjective u
  change upper t (E w) (E (moment z x y) - moment t (V x) (V y)) = 0
  rw [map_sub,r,identity,identity,← e w,b,sub_self]

end LieCharTwo.MomentScale
