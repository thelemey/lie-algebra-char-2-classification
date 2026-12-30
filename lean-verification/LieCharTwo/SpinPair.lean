import LieCharTwo.PencilTable
import LieCharTwo.PencilElimination
import LieCharTwo.CentralWitness

namespace LieCharTwo.SpinPair

open Module LinearMap PencilElimination

variable {k X : Type*} [Field k] [CharP k 2] [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  (B : LinearMap.BilinForm k X) (N : End k X)
  (nd : B.Nondegenerate) (alt : ∀ x, B (N x) x = 0) (rk : finrank k (range N) = 2)

omit [FiniteDimensional k X] in
include alt in
theorem sym (x y : X) : B (N x) y = B (N y) x := by
  have t := alt (x+y)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at t
  rw [← sub_eq_zero,sub_eq_add_neg,PencilTable.minus]
  exact (add_comm _ _).trans t

include alt rk in
theorem formula {x y : X} (e : B (N x) y = 1) (v : X) :
    N v = B (N x) v • N y + B (N y) v • N x := by
  let f := ((LinearMap.flip B x).prod (LinearMap.flip B y)).comp (range N).subtype
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    refine ⟨⟨a • N y + b • N x,(range N).add_mem ((range N).smul_mem _ (mem_range_self _ _))
      ((range N).smul_mem _ (mem_range_self _ _))⟩,?_⟩
    change (B (a • N y + b • N x) x,B (a • N y + b • N x) y) = (a,b)
    simp [alt,e,sym B N alt y x]
  have dim : finrank k (range N) = finrank k (k × k) := by simp [finrank_prod,rk]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto
  refine congrArg Subtype.val (inj (a₁ := ⟨N v,mem_range_self N v⟩) (a₂ := ⟨_,(range N).add_mem
    ((range N).smul_mem (B (N x) v) (mem_range_self _ y)) ((range N).smul_mem (B (N y) v) (mem_range_self _ x))⟩) ?_)
  apply Prod.ext
  · change B (N v) x = B (B (N x) v • N y + B (N y) v • N x) x
    simp [alt,e,sym B N alt y x,sym B N alt v x]
  change B (N v) y = B (B (N x) v • N y + B (N y) v • N x) y
  simp [alt,e,sym B N alt v y]

include nd alt rk in
theorem choose [IsAlgClosed k] (q : X → k)
    (add : ∀ x y, q (N x + N y) = q (N x) + q (N y)) (scale : ∀ c : k, ∀ x, q (c • x) = c^2 * q x) :
    ∃ x y, B (N x) y = 1 ∧ q (N x) = 0 := by
  have : Nontrivial (range N) := finrank_pos_iff.mp (by omega : 0 < finrank k (range N))
  obtain ⟨⟨_,x,rfl⟩,h⟩ := exists_ne (0 : range N)
  obtain ⟨y,e⟩ := CentralWitness.dual B nd (N x) (fun u => h (Subtype.ext u))
  by_cases z : q (N y) = 0
  · exact ⟨y,x,(sym B N alt y x).trans e,z⟩
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (q (N x) / q (N y)) (by decide : 0 < 2)
  refine ⟨x+c • y,y,?_,?_⟩
  · simp [alt,e]
  rw [map_add,add,map_smul,scale,hc,div_mul_cancel₀ _ z,twice (k := k)]

end LieCharTwo.SpinPair
