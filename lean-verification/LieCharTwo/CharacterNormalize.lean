import LieCharTwo.CharacterOrbit
import LieCharTwo.TableDiagram

namespace LieCharTwo.CharacterNormalize

open Module PlaneData PlaneBits CharacterOrbit TableDiagram

attribute [local instance] PlaneLie.ring PlaneLie.algebra

abbrev J := Fin 15

def row : J → I := ![10,11,14,15,18,19,22,23,4,5,6,7,8,9,1]
def move : J → M := ![3,2,5,4,7,6,9,8,15,14,13,12,11,10,0]

theorem clean : ∀ i, D (move i) 2 = 26 ∧ R (move i) 2 = 26 ∧
    D (move i) (row i) = 2 ∧ R (move i) (row i) = 26 ∧
    ∀ j, j < i → D (move i) (row j) = 26 ∧ R (move i) (row j) = 26 := by decide +kernel

theorem covers : (∃ i, row i = 1) ∧ (∀ l, ∃ i, row i = d l) ∧
    (∀ l, ∃ i, row i = u l) ∧ ∀ l, ∃ i, row i = r l := by decide +kernel

variable {k : Type*} [Field k] [CharP k 2] (χ : (I → k) →ₗ[k] k)

theorem reduce (U : Aut k) (p : χ (U (e k 2)) = 1) (n : ℕ) (lt : n ≤ 15) :
    ∃ V : Aut k, χ (V (e k 2)) = 1 ∧ ∀ i : J, i.val < n → χ (V (e k (row i))) = 0 := by
  induction n with
  | zero => exact ⟨U,p,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨V,h,g⟩ := ih (by omega)
    let i : J := ⟨n,by omega⟩
    let c := -χ (V (e k (row i)))
    obtain ⟨A,b⟩ := ChangeTable.move k (move i) c
    obtain ⟨f,t,m,q,l⟩ := clean i
    have fixed (x : I) (s : D (move i) x = 26) (w : R (move i) x = 26) : A (e k x) = e k x := by
      rw [b,s,w,show mask 26 = 0 by rfl,zero,smul_zero,smul_zero,add_zero,add_zero]
    refine ⟨A.trans V,?_,fun j hj => ?_⟩
    · change χ (V (A (e k 2))) = 1
      rw [fixed 2 f t,h]
    change χ (V (A (e k (row j)))) = 0
    by_cases ne : j = i
    · subst j
      rw [b,m,q,show vec k (mask 2) = e k 2 from single k 2,show mask 26 = 0 by rfl,zero,
        smul_zero,add_zero,map_add,map_smul,map_add,map_smul,h,smul_eq_mul,mul_one]
      exact add_neg_cancel _
    have ltj : j < i := by
      apply lt_of_le_of_ne _ ne
      change j.val ≤ n
      exact Nat.le_of_lt_succ hj
    rw [fixed _ (l j ltj).1 (l j ltj).2,g j ltj]

theorem normalize [IsAlgClosed k] (n : χ ≠ 0) :
    ∃ V : Aut k, χ (V (e k 2)) = 1 ∧ χ (V (e k 1)) = 0 ∧
      (∀ i, χ (V (e k (d i))) = 0) ∧ (∀ i, χ (V (e k (u i))) = 0) ∧
      ∀ i, χ (V (e k (r i))) = 0 := by
  obtain ⟨U,h⟩ := pivot χ n
  obtain ⟨V,f,q⟩ := reduce χ U h 15 le_rfl
  have g (a : I) (b : ∃ i, row i = a) : χ (V (e k a)) = 0 := by
    obtain ⟨i,rfl⟩ := b
    exact q i i.isLt
  exact ⟨V,f,g _ covers.1,fun i => g _ (covers.2.1 i),fun i => g _ (covers.2.2.1 i),
    fun i => g _ (covers.2.2.2 i)⟩

end LieCharTwo.CharacterNormalize
