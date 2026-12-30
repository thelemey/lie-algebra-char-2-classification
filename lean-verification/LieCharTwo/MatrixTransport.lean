import LieCharTwo.MatrixRows
import LieCharTwo.Transvections

namespace LieCharTwo.MatrixTransport

open Module LinearMap MatrixRows Transvections FirstPolar

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) (dual : ∀ v, v ≠ 0 → ∃ z, B z v = 1)
  (sym : ∀ u v, B u v = B v u) (alt : B.IsAlt)
  {P Q R S T : End k E}

def Edge (P Q : End k E) := ∃ c : k, ∀ u v, B (P u) v + B (Q v) u = c * B u v

omit [CharP k 2] in
include dual sym alt in
theorem edge [Nontrivial E] {a b l : k} (nb : b ≠ 0)
    (idrow : ∀ u, equation B P Q R S T a b l 1 0 u)
    (test : ∀ u v z, equation B P Q R S T a b l (MatrixTest.wedge B v z) (B v z) u) :
    Edge B (P+Q) (S+T) := transfer B dual sym alt _ _ _ _ _ _ _ _ nb idrow test

theorem diagonal_step {A : End k E}
    (e : Edge B (P+R) (S+A)) (f : Edge B (Q+R) (T+A)) : Edge B (P+Q) (S+T) := by
  obtain ⟨c,h⟩ := e
  obtain ⟨d,g⟩ := f
  refine ⟨c+d,fun u v => ?_⟩
  rw [add_mul,← h,← g]
  simp only [LinearMap.add_apply,map_add]
  linear_combination -(twice (k := k) (B (R u) v)) - twice (k := k) (B (A v) u)

omit [CharP k 2] in
include sym in
theorem triangle (e : Edge B P Q) (f : Edge B Q R) (g : Edge B P R) : Edge B P P := by
  obtain ⟨a,h⟩ := e
  obtain ⟨b,i⟩ := f
  obtain ⟨c,j⟩ := g
  refine ⟨a-b+c,fun u v => ?_⟩
  rw [add_mul,sub_mul,← h,sym u v,← i,← j]
  abel

omit [CharP k 2] in
theorem polar (e : Edge B P P) : ∃ c : k, ∀ u v,
    pol (fun x => B (P x) x) u v = c * B u v := by
  obtain ⟨c,h⟩ := e
  refine ⟨c,fun u v => ?_⟩
  simp only [pol,map_add,LinearMap.add_apply,← h]
  abel

include dual sym in
theorem scalar (e : Edge B P P) (f : Edge B P Q) : ∃ c : k, P + Q = c • (1 : End k E) := by
  obtain ⟨a,h⟩ := e
  obtain ⟨b,g⟩ := f
  refine ⟨a+b,?_⟩
  ext v
  apply sub_eq_zero.mp
  by_contra n
  obtain ⟨u,t⟩ := dual _ n
  rw [sym,map_sub,LinearMap.sub_apply,LinearMap.add_apply,map_add,LinearMap.add_apply,LinearMap.smul_apply,
    one_apply_eq_self,map_smul,LinearMap.smul_apply,smul_eq_mul,sym v u] at t
  apply zero_ne_one (α := k)
  linear_combination t - h u v - g u v + twice (k := k) (B (P u) v)

include sym in
theorem square {H J K : End k E}
    (e : Edge B (P+Q) S) (f : Edge B S (H+J))
    (g : Edge B (P+R) (H+K)) (h : Edge B (Q+R) (J+K)) :
    Edge B (P+Q) (P+Q) := triangle B sym e f (diagonal_step B g h)end LieCharTwo.MatrixTransport
