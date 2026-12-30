import LieCharTwo.BasisJacobi
import LieCharTwo.IsotropicFlag
import LieCharTwo.PencilElimination

namespace LieCharTwo.DirectionRank

open Module LinearMap

variable {k V I : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [Fintype I] (h : I → V) (χ : I → V →ₗ[k] k)
  (sym : ∀ i j, χ i (h j) = χ j (h i)) (diag : ∀ i, χ i (h i) = 0)
  (sep : ∀ x ∈ Submodule.span k (Set.range h), (∀ i, χ i x = 0) → x = 0)

include sym in
theorem realize (top : Submodule.span k (Set.range h) = ⊤) :
    ∃ B : LinearMap.BilinForm k V, ∀ i x, B x (h i) = χ i x := by
  classical
  let b := Pi.basisFun k I
  let A := b.constr k h
  let F := b.constr k χ
  have g : range A = ⊤ := by
    apply top_unique
    rw [← top]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,by simp [A]⟩
  obtain ⟨s,e⟩ := LinearMap.exists_rightInverse_of_surjective A g
  refine ⟨F.comp s,fun i x => ?_⟩
  have w (v : I → k) : F v (h i) = χ i (A v) := by
    refine BasisJacobi.extend b (P := fun y => F y (h i) = χ i (A y))
      ?_ (by simp) ?_ ?_ v
    · intro j; simpa only [F,A,Module.Basis.constr_basis] using sym j i
    · intro y z u t; rw [map_add,LinearMap.add_apply,map_add,map_add,u,t]
    intro c y u; rw [map_smul,LinearMap.smul_apply,map_smul,map_smul,u]
  rw [comp_apply,w,show A (s x) = x from LinearMap.congr_fun e x]

include sym diag sep in
theorem even [FiniteDimensional k V] (top : Submodule.span k (Set.range h) = ⊤) :
    Even (finrank k V) := by
  obtain ⟨B,hB⟩ := realize h χ sym top
  have m (x : V) : x ∈ Submodule.span k (Set.range h) := by rw [top]; trivial
  have t (i : I) (x : V) : B (h i) x = χ i x := by
    have a := m x
    induction a using Submodule.span_induction with
    | mem y e => obtain ⟨j,rfl⟩ := e; rw [hB,sym]
    | zero => simp
    | add y z _ _ u v => rw [map_add,map_add,u,v]
    | smul c y _ u => rw [map_smul,map_smul,u]
  have s (x y : V) : B x y = B y x := by
    have a := m x
    induction a using Submodule.span_induction with
    | mem v e => obtain ⟨j,rfl⟩ := e; rw [hB,t]
    | zero => simp
    | add u v _ _ p q => rw [map_add,LinearMap.add_apply,map_add,p,q]
    | smul c u _ p => rw [map_smul,LinearMap.smul_apply,map_smul,p]
  have nd : B.Nondegenerate := by
    constructor
    · intro x r; exact sep x (m x) (fun i => (hB i x).symm.trans (r _))
    intro x r; exact sep x (m x) (fun i => (t i x).symm.trans (r _))
  have alt : B.IsAlt := by
    intro x
    have a := m x
    induction a using Submodule.span_induction with
    | mem y e => obtain ⟨j,rfl⟩ := e; rw [hB,diag]
    | zero => simp
    | add u v _ _ p q =>
      rw [map_add,LinearMap.add_apply,map_add,map_add,p,q,zero_add,add_zero,s,
        PencilElimination.twice (k := k)]
    | smul c u _ p => rw [map_smul,LinearMap.smul_apply,map_smul,p,smul_zero,smul_zero]
  have f : StrictFamily (fun _ : Unit => (0 : End k V)) :=
    ⟨fun n => if n = 0 then ⊥ else ⊤,by simp,⟨1,by simp⟩,fun _ _ _ _ => by simp⟩
  exact f.even alt nd (by intros; simp)

include sym diag sep in
theorem rank [FiniteDimensional k V] :
    Even (finrank k (Submodule.span k (Set.range h))) := by
  let U := Submodule.span k (Set.range h)
  let v : I → U := fun i => ⟨h i,Submodule.subset_span ⟨i,rfl⟩⟩
  apply even v (fun i => (χ i).comp U.subtype) sym diag
  · intro x _ a; exact Subtype.ext (sep x x.property a)
  apply top_unique
  intro x _
  let M := Submodule.span k (Set.range v)
  have f : U ≤ M.map U.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨v i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  obtain ⟨y,m,e⟩ := f x.property
  exact U.subtype_injective (show U.subtype y = U.subtype x from e) ▸ m

end LieCharTwo.DirectionRank
