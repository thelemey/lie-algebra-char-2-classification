import LieCharTwo.FrameDimension
import LieCharTwo.BinaryDiagonal

namespace LieCharTwo.SectionCentral

open Module LinearMap FanoDirections BinaryDiagonal

variable {k Q : Type*} [Field k] [CharP k 2] [LieRing Q] [LieAlgebra k Q]
  (S : Frame k Q 3)

theorem diagonalize {n : ℕ} (T : Frame k Q n) (D : LieDerivation k Q Q) (m : D ∈ Submodule.span k (Set.range T.op)) :
    ∃ c : Index n → k, (∀ a b, c (a+b) = c a + c b) ∧ ∀ a, ∀ w ∈ T.X a, D w = c a • w := by
  induction m using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact ⟨fun a => scalar k (a i),by intros; simp,fun _ _ h => h i⟩
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | add u v _ _ a b =>
    obtain ⟨c,e,h⟩ := a
    obtain ⟨d,f,g⟩ := b
    exact ⟨fun i => c i+d i,fun i j => by dsimp only; rw [e,f]; ring,
      fun i w m => by dsimp only; rw [LieDerivation.add_apply,h _ _ m,g _ _ m,add_smul]⟩
  | smul a u _ b =>
    obtain ⟨c,e,h⟩ := b
    exact ⟨fun j => a*c j,fun i j => by dsimp only; rw [e,mul_add],
      fun i w m => by dsimp only; rw [LieDerivation.smul_apply,h _ _ m,smul_smul]⟩

theorem acts (D : LieDerivation k Q Q) (c : I → k)
    (sum : ∀ a b, c (a+b) = c a + c b)
    (m : ∀ a, ∀ x ∈ S.X a, D x = c a • x) : D ∈ Submodule.span k (Set.range S.op) := by
  let A (i : Fin 3) := c (bit i) • S.op i
  have act (i : Fin 3) (a : I) (x : Q) (h : x ∈ S.X a) :
      A i x = (scalar k (a i) * c (bit i)) • x := by
    unfold A
    rw [LieDerivation.smul_apply,h i,smul_smul,mul_comm]
  have e : D = A 0 + (A 1 + A 2) := by
    apply LieDerivation.ext
    intro x
    refine extend S.X S.span_weights (P := fun y => D y = (A 0 + (A 1 + A 2)) y)
      ?_ (by simp) (by intro a b r t; rw [map_add,map_add,r,t]) x
    intro a y l
    rw [m _ _ l,expand c sum,LieDerivation.add_apply,LieDerivation.add_apply,
      act _ _ _ l,act _ _ _ l,act _ _ _ l]
    simp [Fin.sum_univ_succ,add_smul]
  have a (i) : A i ∈ Submodule.span k (Set.range S.op) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [e]; exact Submodule.add_mem _ (a _) (Submodule.add_mem _ (a _) (a _))

theorem central_weight {x : Q} (h : ad k Q x = 0) : x ∈ S.H := by
  have z (D : LieDerivation k Q Q) (m : Generated D) : D x = 0 := by
    induction m with
    | base y =>
      rw [ad_apply,← lie_skew,← ad_apply (k := k),h,LieDerivation.zero_apply,neg_zero]
    | add _ _ u v => rw [LieDerivation.add_apply,u,v,zero_add]
    | smul a _ u => rw [LieDerivation.smul_apply,u,smul_zero]
    | bracket _ _ u v => rw [LieDerivation.lie_apply,u,v,map_zero,map_zero,sub_zero]
    | sq _ u => rw [square_apply,u,map_zero]
  intro i
  simp [z (S.op i) (S.inside i)]

theorem criterion (e : ∀ a, ∀ x ∈ S.X a, square (ad k Q x) ∈ Submodule.span k (Set.range S.op))
    (d : ∀ x ∈ S.H, ad k Q x ∈ Submodule.span k (Set.range S.op)) : S.SelfCentralizing := by
  intro D t
  have m : D ∈ (envelope k Q).toSubmodule := t.1
  rw [FrameDimension.from_roots S e] at m
  obtain ⟨A,u,B,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  apply Submodule.add_mem _ u
  apply d
  intro i
  have f := t.2 i
  rw [lie_add,(FrameDimension.central S u).2,zero_add,bracket_ad] at f
  have g := central_weight S f i
  rw [S.idem] at g
  simpa using g

end LieCharTwo.SectionCentral
