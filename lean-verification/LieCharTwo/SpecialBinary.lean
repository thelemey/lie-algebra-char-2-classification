import LieCharTwo.SpecialRanks
import LieCharTwo.PencilPolarization

namespace LieCharTwo.SpecialBinary

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilElimination LinearMap

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I}
  (nd : (form W G.χ i j).Nondegenerate) (N : End k (W i)) (nil : ∀ a, N (N a) = 0)
  (adj : ∀ x y, form W G.χ i j (N x) y = form W G.χ i j x (N y))
  (d c : k) (nc : c ≠ 0)
  (pencil : ∀ x y, form W G.χ i l x y = d * form W G.χ i j x y + c * form W G.χ i j (N x) y)
  (test : ∀ x : W i, N x = 0 → G.χ l (G.sqr x) = d^2 * G.χ j (G.sqr x))

omit [FiniteDimensional k L] [CharP k 2] in
theorem alt (j : I) (x : W i) : form W G.χ i j x x = 0 := by
  change G.χ j ⁅(x : L),(x : L)⁆ = 0
  rw [lie_self,map_zero]

omit [CharP k 2] in
include nd nil adj nc pencil in
theorem ranks (hi : i ≠ 0) (nz : N ≠ 0) : finrank k (range N) = 2 ∨ finrank k (range N) = 4 := by
  have p : PencilChains.Paired (form W G.χ i j) N := by
    refine ⟨nd,alt G j,?_,adj⟩
    intro x
    have t := pencil x x
    rw [alt,alt,mul_zero,zero_add] at t
    exact (mul_eq_zero.mp t.symm).resolve_left nc
  have lo : 0 < finrank k (range N) := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
    (fun e => nz (range_eq_bot.mp e)))
  have high := Submodule.finrank_mono (show range N ≤ ker N by rintro _ ⟨a,rfl⟩; exact nil a)
  have t := N.finrank_range_add_finrank_ker
  rw [G.dim i hi] at t
  have e := PencilChains.even_rank p 1
  rw [pow_one] at e
  obtain ⟨r,hr⟩ := e
  omega

omit [CharP k 2] in
include nd pencil test in
theorem binary (hi : i ≠ 0) (rk : finrank k (range N) = 2) : d = 0 ∨ d = 1 := by
  have dim := N.finrank_range_add_finrank_ker
  rw [G.dim i hi] at dim
  obtain ⟨x,hx,y,hy,ne⟩ := PencilPolarization.pair _ nd N (by omega)
  have t := test (x+y) ((ker N).add_mem hx hy)
  rw [Submodule.coe_add,G.pol,map_add,map_add,map_add,map_add,test x hx,test y hy] at t
  have e : d^2 * G.χ j ⁅(x : L),(y : L)⁆ = G.χ l ⁅(x : L),(y : L)⁆ := by linear_combination -t
  change d^2 * form W G.χ i j x y = form W G.χ i l x y at e
  rw [pencil,mem_ker.mp hx,map_zero,LinearMap.zero_apply,mul_zero,add_zero] at e
  have h := mul_right_cancel₀ ne e
  by_cases a : d = 0
  · exact Or.inl a
  exact Or.inr (mul_left_cancel₀ a (by rw [← sq,h,mul_one]))

omit [FiniteDimensional k L] in
theorem separate {d e f : k} (sum : f = d + e) (n0 : d ≠ 0) (n1 : d ≠ 1) :
    ¬ ((e = 0 ∨ e = 1) ∧ (f = 0 ∨ f = 1)) := by
  have t : d = f + e := by rw [sum,add_assoc,twice (k := k),add_zero]
  rintro ⟨a,b⟩
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp only [add_zero,zero_add,twice (k := k)] at t <;> contradiction

omit [FiniteDimensional k L] in
theorem result {d e f : k} (sum : f = d + e) (n0 : d ≠ 0) (n1 : d ≠ 1) (r s : ℕ)
    (low : r = 2 ∨ r = 4) (high : s = 2 ∨ s = 4) (ne : ¬ (r = 4 ∧ s = 4))
    (left : r = 2 → e = 0 ∨ e = 1) (right : s = 2 → f = 0 ∨ f = 1) :
    (r = 2 ∧ s = 4 ∧ (e = 0 ∨ e = 1) ∧ f ≠ 0 ∧ f ≠ 1) ∨
    (s = 2 ∧ r = 4 ∧ (f = 0 ∨ f = 1) ∧ e ≠ 0 ∧ e ≠ 1) := by
  have t := separate sum n0 n1
  grind

end LieCharTwo.SpecialBinary
