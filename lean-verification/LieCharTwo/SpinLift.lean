import LieCharTwo.SpinScalar
import LieCharTwo.SpinPair

namespace LieCharTwo.SpinLift

open Module LinearMap PencilElimination

variable {k X : Type*} [Field k] [CharP k 2] [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  (B : LinearMap.BilinForm k X) (N : End k X)
  (alt : ∀ x, B (N x) x = 0) (rk : finrank k (range N) = 2)

  (nil : ∀ x, N (N x) = 0) {x y : X} (e : B (N x) y = 1)
  {V : Type*} [AddCommGroup V] [Module k V] (P : X →ₗ[k] End k V) (D : End k V)
  (rigid : SpinScalar.TrivialComm P)
  (weyl : ∀ a b v, P a (P b v) = P b (P a v) + B a b • v)
  (lift : ∀ a v, D (P a v) = P a (D v) + P (N a) v)
  (sq : ∀ v, D (D v) = 0) (sing : ∀ v, P (N x) (P (N x) v) = 0)

omit [FiniteDimensional k X] in
include alt nil weyl in
theorem commute (a b : X) (v : V) : P (N a) (P (N b) v) = P (N b) (P (N a) v) := by
  rw [weyl,SpinPair.sym B N alt a (N b),nil,map_zero,LinearMap.zero_apply,zero_smul,add_zero]

include alt rk nil e rigid weyl lift sq sing in
theorem equal (v : V) : D v = P (N y) (P (N x) v) := by
  let C := D + (P (N y)).comp (P (N x))
  have val (u : V) : C u = D u + P (N y) (P (N x) u) := rfl
  have t : ∀ u, C (C u) = 0 := by
    intro u
    rw [val,val,map_add,sq,zero_add,lift,lift,nil,nil,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
      add_zero,add_zero,map_add,map_add,commute B N alt nil P weyl x y,sing,map_zero,map_zero,add_zero,twice (k := k)]
  have c (a : X) (u : V) : C (P a u) = P a (C u) := by
    rw [val,val,lift,SpinPair.formula B N alt rk e a,weyl (N x) a,map_add,map_add,weyl (N y) a]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    generalize B (N x) a • P (N y) u = b
    generalize B (N y) a • P (N x) u = d
    calc
      _ = P a (D u) + P a (P (N y) (P (N x) u)) + (b+b) + (d+d) := by abel
      _ = _ := by rw [twice (k := k),twice (k := k),add_zero,add_zero]
  have h := rigid C t c v
  rw [val] at h
  exact (neg_eq_of_add_eq_zero_left h).symm.trans (neg_eq_of_add_eq_zero_left (twice (k := k) _))

include alt rk nil e rigid weyl lift sq sing in
theorem image (full : range D = ker D) : range (P (N x)) = range D ∧ ker (P (N x)) = range D := by
  have t := equal B N alt rk nil e P D rigid weyl lift sq sing
  have a : range D ≤ range (P (N x)) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨P (N y) v,(commute B N alt nil P weyl x y v).trans (t v).symm⟩
  have b : range (P (N x)) ≤ ker (P (N x)) := by
    rintro _ ⟨v,rfl⟩
    exact mem_ker.mpr (sing v)
  have c : ker (P (N x)) ≤ range D := by
    rw [full]
    intro u hu
    rw [mem_ker,t,mem_ker.mp hu,map_zero]
  exact ⟨le_antisymm (b.trans c) a,le_antisymm c (a.trans b)⟩

include alt rk nil e rigid weyl lift sq sing in
theorem nonsingular [Nontrivial V] (full : range D = ker D) : ¬ ∀ v, P (N y) (P (N y) v) = 0 := by
  intro z
  have t := equal B N alt rk nil e P D rigid weyl lift sq sing
  have a := (image B N alt rk nil e P D rigid weyl lift sq sing full).2
  have sub : ker (P (N x)) ≤ ker (P (N y)) := by
    rw [a]
    rintro _ ⟨v,rfl⟩
    rw [mem_ker,t,z]
  obtain ⟨u,nu⟩ := exists_ne (0 : V)
  obtain ⟨v,nv,hv⟩ : ∃ v, v ≠ 0 ∧ P (N x) v = 0 := by
    by_cases h : P (N x) u = 0
    · exact ⟨u,nu,h⟩
    exact ⟨_,h,sing u⟩
  have b : P (N x) (P x v) = 0 := by rw [weyl,hv,alt,map_zero,zero_smul,add_zero]
  have c := mem_ker.mp (sub (mem_ker.mpr b))
  rw [weyl,mem_ker.mp (sub (mem_ker.mpr hv)),SpinPair.sym B N alt y x,e,one_smul,map_zero,zero_add] at c
  exact nv c

end LieCharTwo.SpinLift
