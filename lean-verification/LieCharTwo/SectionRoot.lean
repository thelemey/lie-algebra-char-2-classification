import LieCharTwo.SectionMatch

namespace LieCharTwo.SectionRoot

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionIntrinsic

omit [FiniteDimensional k L] [IsAlgClosed k] in
include k in
theorem cancel {v x : L} (d : ⁅x,v⁆ = 0) (e : ∀ y : L, ⁅x,⁅x,y⁆⁆ = ⁅v,⁅v,y⁆⁆) (y : L) :
    ⁅x+v,⁅x+v,y⁆⁆ = 0 := by
  have t := leibniz_lie x v y
  rw [d,zero_lie,zero_add] at t
  rw [add_lie,add_lie,lie_add,lie_add,t,add_assoc,← add_assoc ⁅v,⁅x,y⁆⁆,double_zero k,
    zero_add,e,double_zero k]

def Rule (T : Frame k L n) (i : Index n) (v : L) (D : End k (T.X i)) :=
  range D = ker D ∧ finrank k (ker D) = 4 ∧
  (∀ x : T.X i, Thin (T.X i) x ↔ x ∈ ker D) ∧
  (∀ x y : T.X i, x ∈ ker D → y ∈ ker D → ⁅(x : L),(y : L)⁆ = 0) ∧
  ∃ (z : T.X i) (f : ker D →ₗ[k] k), f ≠ 0 ∧ ∀ x : ker D,
    ⁅(z : L),(x.val : L)⁆ = f x • v ∧
    ∀ y : L, ⁅(x.val : L),⁅(x.val : L),y⁆⁆ = f x ^ 2 • ⁅v,⁅v,y⁆⁆ ∧
      ⁅(x.val : L) + ⁅(z : L),(x.val : L)⁆,⁅(x.val : L) + ⁅(z : L),(x.val : L)⁆,y⁆⁆ = 0

include h rows in
theorem rule (ni : i ≠ 0) {v : L} (m : Mark T i v) : ∃ D, Rule T i v D := by
  obtain ⟨D,a,b,c,e⟩ := SectionIntrinsic.kernel p h rows ni
  obtain ⟨z,l,⟨w,r,t,n⟩,g⟩ := SectionMatch.simultaneous p h rows ni v m
  obtain ⟨φ,o⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton k L v) (ker_eq_bot.mpr (smul_left_injective k m.2.1))
  have u : φ v = 1 := by simpa using DFunLike.congr_fun o 1
  let A := (LieAlgebra.ad k L z : End k L)
  let f := φ.comp (A.comp ((T.X i).subtype.comp (ker D).subtype))
  have q (x : ker D) : ⁅z,(x.val : L)⁆ = f x • v := by
    obtain ⟨s,o⟩ := m.1 _ x.val.property ((c _).mpr x.property) z l
    change ⁅z,(x.val : L)⁆ = φ ⁅z,(x.val : L)⁆ • v
    rw [PencilJacobi.symm (k := k) z,o,map_smul,u,smul_eq_mul,mul_one]
  refine ⟨D,a,b,c,e,⟨z,l⟩,f,?_,fun x => ⟨q x,fun y => ?_⟩⟩
  · intro j
    have d : ⁅z,w⁆ = f ⟨⟨w,r⟩,(c _).mp t⟩ • v := q ⟨⟨w,r⟩,(c _).mp t⟩
    rw [j,LinearMap.zero_apply,zero_smul] at d
    exact n ((PencilJacobi.symm (k := k) _ _).trans d)
  have d := g _ x.val.property ((c _).mpr x.property)
  rw [PencilJacobi.symm (k := k) (x.val : L) z] at d
  constructor
  · rw [d,q,smul_lie,smul_lie,lie_smul,smul_smul,pow_two]
  exact cancel (k := k) (by
    rw [← lie_skew,p.act _ (T.same_mem_H l x.val.property) _ _ x.val.property,
      FullEight.diagonal p l x.val.property,zero_smul,neg_zero]) d y

end LieCharTwo.SectionRoot
