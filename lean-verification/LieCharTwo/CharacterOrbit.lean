import LieCharTwo.ChangeTable
import LieCharTwo.PencilIsotropic

namespace LieCharTwo.CharacterOrbit

open Module PlaneData PlaneBits

attribute [local instance] PlaneLie.ring PlaneLie.algebra

set_option maxHeartbeats 2000000

theorem reach : ∀ i : I, i = 0 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨
    ∃ (a : M) (j : I), (j = 0 ∨ j = 3) ∧ D a j = i.val ∧ R a j = 26 := by
  decide +kernel

variable {k : Type*} [Field k] [CharP k 2] (χ : (I → k) →ₗ[k] k)

abbrev Aut (k : Type*) [Field k] [CharP k 2] := (I → k) ≃ₗ⁅k⁆ (I → k)

def vanish (i : I) := ∀ U : Aut k, χ (U (e k i)) = 0

theorem step {i j : I} (a : M) (n : vanish χ j) (d : D a j = i.val) (r : R a j = 26) : vanish χ i := by
  obtain ⟨U,h⟩ := ChangeTable.move k a 1
  intro V
  have t : χ (V (U (e k j))) = 0 := n (U.trans V)
  rw [h,d,r,single,one_smul,show mask 26 = 0 by rfl,zero,smul_zero,add_zero,
    map_add,map_add,n V,zero_add] at t
  exact t

theorem spans (a : vanish χ 0) (b : vanish χ 3) : χ = 0 := by
  have f : vanish χ 2 := by
    obtain ⟨U,h⟩ := ChangeTable.move k 0 1
    intro V
    have t : χ (V (U (e k 3))) = 0 := b (U.trans V)
    have g : U (e k 3) = e k 3 + e k 0 + e k 2 := by
      rw [h,show D 0 3 = (0 : I).val by decide,show R 0 3 = (2 : I).val by decide,
        single,single,one_smul,one_pow,one_smul]
    simpa only [g,map_add,b V,a V,zero_add] using t
  have u : vanish χ 10 := step χ 2 a (by decide) (by decide)
  have w : vanish χ 13 := step χ 3 b (by decide) (by decide)
  have t : vanish χ 1 := by
    obtain ⟨U,h⟩ := ChangeTable.move k 2 1
    intro V
    have q : χ (V (U (e k 13))) = 0 := w (U.trans V)
    have g : U (e k 13) = e k 13 + e k 1 + e k 10 := by
      rw [h,show D 2 13 = (1 : I).val by decide,show R 2 13 = (10 : I).val by decide,
        single,single,one_smul,one_pow,one_smul]
    simpa only [g,map_add,u V,w V,zero_add,add_zero] using q
  apply (e k).ext
  intro i
  let A : Aut k := { LinearEquiv.refl k (I → k) with map_lie' := by intros; rfl }
  suffices n : vanish χ i from n A
  rcases reach i with rfl|rfl|rfl|rfl|⟨l,j,h,d,r⟩
  · exact a
  · exact b
  · exact f
  · exact t
  exact step χ l (j := j) (by rcases h with rfl|rfl; exact a; exact b) d r

theorem pivot [IsAlgClosed k] (n : χ ≠ 0) : ∃ U : Aut k, χ (U (e k 2)) = 1 := by
  have q : ∃ V : Aut k, χ (V (e k 0)) ≠ 0 ∨ χ (V (e k 3)) ≠ 0 := by
    by_contra! h
    exact n (spans χ (fun V => (h V).1) (fun V => (h V).2))
  obtain ⟨V,g⟩ := q
  let a := χ (V (e k 3))
  let b := χ (V (e k 0))
  let d := χ (V (e k 2))
  obtain ⟨c,hc⟩ : ∃ c : k, d+c*b+c^2*a = 1 := by
    by_cases f : a = 0
    · have nb : b ≠ 0 := g.resolve_right (not_not.mpr f)
      refine ⟨(1-d)/b,?_⟩
      rw [f,mul_zero,add_zero,div_mul_cancel₀ _ nb]; ring
    obtain ⟨c,h⟩ := PencilIsotropic.root f b (d-1)
    exact ⟨c,by linear_combination h⟩
  obtain ⟨U,h⟩ := ChangeTable.move k 1 c
  refine ⟨U.trans V,?_⟩
  change χ (V (U (e k 2))) = 1
  rw [h,show D 1 2 = (0 : I).val by decide,show R 1 2 = (3 : I).val by decide,single,single]
  simp only [map_add,map_smul,smul_eq_mul]
  exact hc

end LieCharTwo.CharacterOrbit
