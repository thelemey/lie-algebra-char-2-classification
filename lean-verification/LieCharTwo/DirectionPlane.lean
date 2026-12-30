import LieCharTwo.DirectionRank

namespace LieCharTwo.DirectionPlane

open Module LinearMap

variable {k V I : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup I]

omit [CharP k 2] in
theorem independent (f : V →ₗ[k] k) {x y : V} (n : x ≠ 0) (a : f x = 0) (b : f y ≠ 0) :
    finrank k ((k ∙ x) ⊔ (k ∙ y) : Submodule k V) = 2 := by
  have m : y ≠ 0 := fun h => b (by rw [h,map_zero])
  have e : Disjoint (k ∙ x) (k ∙ y) := by
    apply Submodule.disjoint_def.mpr
    intro w u v
    obtain ⟨r,h⟩ := Submodule.mem_span_singleton.mp u
    obtain ⟨s,g⟩ := Submodule.mem_span_singleton.mp v
    have d := congrArg f (g.trans h.symm)
    rw [map_smul,map_smul,a,smul_zero] at d
    rw [← g,(smul_eq_zero.mp d).resolve_right b,zero_smul]
  have t := Submodule.finrank_sup_add_finrank_inf_eq (k ∙ x) (k ∙ y)
  rw [e.eq_bot,finrank_bot,finrank_span_singleton n,finrank_span_singleton m,add_zero] at t
  exact t

omit [CharP k 2] in
theorem contain {A B : Submodule k V} (d : finrank k A = 2) (f : V →ₗ[k] k)
    {x y : V} (n : x ≠ 0) (a : f x = 0) (b : f y ≠ 0)
    (u : x ∈ A) (v : y ∈ A) (s : x ∈ B) (t : y ∈ B) : A ≤ B := by
  have e : (k ∙ x) ⊔ (k ∙ y) = A := Submodule.eq_of_le_of_finrank_eq
    (sup_le (Submodule.span_singleton_le_iff_mem.mpr u) (Submodule.span_singleton_le_iff_mem.mpr v))
    ((independent f n a b).trans d.symm)
  rw [← e]
  exact sup_le (Submodule.span_singleton_le_iff_mem.mpr s) (Submodule.span_singleton_le_iff_mem.mpr t)

/-- Conditions after normalizing the canonical directions and lifting the plane diagonals. -/
structure System (J : I → Submodule k V) (χ : I → V →ₗ[k] k) (h : I → V) : Prop where
  zero : J 0 = ⊥
  size : ∀ i, i ≠ 0 → finrank k (J i) = 2
  mem : ∀ i, h i ∈ J i
  add : ∀ i j, h (i+j) = h i + h j
  sym : ∀ i j, χ i (h j) = χ j (h i)
  diag : ∀ i, ∀ x ∈ J i, χ i x = 0
  cross : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → χ i (h j) ≠ 0
  common : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∃ z, z ≠ 0 ∧ z ∈ J i ∧ z ∈ J j ∧ z ∈ J (i+j)
  project : ∀ i j l, i ≠ 0 → j ≠ 0 → i ≠ j → l ≠ 0 → l ≠ i → l ≠ j → l ≠ i+j →
    ∀ x ∈ J l, χ i x = 0 → χ j x = 0 → x = 0

variable {J : I → Submodule k V} {χ : I → V →ₗ[k] k} {h : I → V} (p : System J χ h)
  {i j : I} (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)

omit [CharP k 2] in
include a b c p in
theorem three : (⨆ u, J u) = J i ⊔ J j ∧ finrank k (J i ⊔ J j : Submodule k V) = 3 := by
  obtain ⟨z,n,x,y,r⟩ := p.common i j a b c
  have t : finrank k (J i ⊓ J j : Submodule k V) = 1 := by
    have nz : finrank k (J i ⊓ J j : Submodule k V) ≠ 0 := by
      intro u
      have m : z ∈ J i ⊓ J j := ⟨x,y⟩
      rw [Submodule.finrank_eq_zero.mp u,Submodule.mem_bot] at m
      exact n m
    have g : finrank k (J i ⊓ J j : Submodule k V) ≤ 2 :=
      (Submodule.finrank_mono (inf_le_left : J i ⊓ J j ≤ J i)).trans_eq (p.size i a)
    by_contra f
    have e : J i ⊓ J j = J i := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [p.size _ a]; omega)
    have w : h i ∈ J i ⊓ J j := by rw [e]; exact p.mem i
    exact p.cross j i b a c.symm (p.diag j _ w.2)
  have g := Submodule.finrank_sup_add_finrank_inf_eq (J i) (J j)
  rw [t,p.size i a,p.size j b] at g
  refine ⟨le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup J i) (le_iSup J j)),by omega⟩
  by_cases u : l = 0
  · rw [u,p.zero]; exact bot_le
  by_cases v : l = i
  · rw [v]; exact le_sup_left
  by_cases w : l = j
  · rw [w]; exact le_sup_right
  by_cases q : l = i+j
  · subst l
    refine contain (p.size _ u) (χ i) n (p.diag i _ x) (p.cross i _ a u v.symm)
      r (p.mem _) (Submodule.mem_sup_left x) ?_
    rw [p.add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (p.mem i)) (Submodule.mem_sup_right (p.mem j))
  obtain ⟨s,ns,sl,si,_⟩ := p.common l i u a v
  obtain ⟨d,nd,dl,dj,_⟩ := p.common l j u b w
  have e : χ i d ≠ 0 := fun f => nd (p.project i j l a b c u v w q d dl f (p.diag j _ dj))
  exact contain (p.size _ u) (χ i) ns (p.diag i _ si) e sl dl (Submodule.mem_sup_left si)
    (Submodule.mem_sup_right dj)

include a b c p in
theorem two [Fintype I] (sep : ∀ x ∈ ⨆ l, J l, (∀ l, χ l x = 0) → x = 0) :
    finrank k (Submodule.span k (Set.range h)) = 2 := by
  have le : Submodule.span k (Set.range h) ≤ ⨆ u, J u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact le_iSup J u (p.mem u)
  have e := DirectionRank.rank h χ p.sym (fun u => p.diag u _ (p.mem u)) (fun x m => sep x (le m))
  have g := Submodule.finrank_mono le
  obtain ⟨r,t⟩ := three p a b c
  rw [r,t] at g
  have n : h i ≠ 0 := fun q => p.cross j i b a c.symm (by rw [q,map_zero])
  have w : (k ∙ h i) ⊔ (k ∙ h j) ≤ Submodule.span k (Set.range h) :=
    sup_le (Submodule.span_singleton_le_iff_mem.mpr (Submodule.subset_span ⟨i,rfl⟩))
      (Submodule.span_singleton_le_iff_mem.mpr (Submodule.subset_span ⟨j,rfl⟩))
  have u := Submodule.finrank_mono w
  rw [independent (χ i) n (p.diag i _ (p.mem i)) (p.cross i j a b c)] at u
  obtain ⟨_,m⟩ := e
  omega

end LieCharTwo.DirectionPlane
