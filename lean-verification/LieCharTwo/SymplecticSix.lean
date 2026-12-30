import LieCharTwo.SymplecticFour
import LieCharTwo.GradedSix

namespace LieCharTwo.SymplecticSix

open Module LinearMap SymplecticFour SpinPlane

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  (B : LinearMap.BilinForm k E) (nd : B.Nondegenerate) (alt : B.IsAlt)
  (sym : ∀ x y, B x y = B y x) (dim : finrank k E = 4)

def operators : Submodule k (End k E) where
  carrier := {A | ∀ x, B (A x) x = 0}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro D F d e x
    rw [LinearMap.add_apply,map_add,LinearMap.add_apply,d x,e x,zero_add]
  smul_mem' := by
    intro c D d x
    rw [LinearMap.smul_apply,map_smul,LinearMap.smul_apply,d x,smul_zero]

omit [FiniteDimensional k E] in
theorem wedge (u v : E) : phi B u v ∈ operators B := by
  intro x
  rw [SymplecticFour.apply,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm,PencilElimination.twice (k := k)]

omit [FiniteDimensional k E] in
theorem symmetric {D : End k E} (h : D ∈ operators B) (x y : E) : B (D x) y = B (D y) x := by
  have t := h (x+y)
  rw [map_add D,map_add B,map_add,LinearMap.add_apply,LinearMap.add_apply,h x,h y,zero_add,add_zero] at t
  apply add_right_cancel (b := B (D y) x)
  rw [add_comm _ (B (D y) x),t,PencilElimination.twice (k := k)]

def coords (e : Fin 4 → E) : operators B →ₗ[k] Fin 6 → k where
  toFun D i := B (D.val (e (first i))) (e (second i))
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem six : ∀ i j : Fin 4, i = j ∨ ∃ l, (i = first l ∧ j = second l) ∨ (i = second l ∧ j = first l) := by decide

include nd dim in
theorem upper : finrank k (operators B) ≤ 6 := by
  let e := Module.finBasisOfFinrankEq k E dim
  have a : Function.Injective (coords B e) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro D hd
    have g : coords B e D = 0 := mem_ker.mp hd
    have f (i j) : B (D.val (e i)) (e j) = 0 := by
      rcases six i j with rfl|⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact D.property _
      · exact congrFun g l
      rw [symmetric B D.property]
      exact congrFun g l
    show D = 0
    apply Subtype.ext
    apply e.ext
    intro i
    apply nd.1
    have v : B (D.val (e i)) = 0 := e.ext (fun j => f i j)
    intro x; rw [v]; rfl
  simpa using finrank_le_finrank_of_injective a

omit [CharP k 2] in
include nd dim in
theorem lower (S : Submodule k (End k E)) (h : ∀ x y, phi B x y ∈ S) : 6 ≤ finrank k S := by
  have t := GradedSix.lower B nd dim S.subtype LinearMap.id Function.injective_id
    (fun x y => ⟨⟨_,h x y⟩,fun _ => rfl⟩)
  rwa [Submodule.range_subtype] at t

include nd dim in
theorem size : finrank k (operators B) = 6 :=
  le_antisymm (upper B nd dim) (lower B nd dim _ (wedge B))

include nd dim in
theorem span : Submodule.span k {D | ∃ u v, D = phi B u v} = operators B := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,v,rfl⟩
    exact wedge B u v
  rw [size B nd dim]
  exact lower B nd dim _ (fun u v => Submodule.subset_span ⟨u,v,rfl⟩)

end LieCharTwo.SymplecticSix
