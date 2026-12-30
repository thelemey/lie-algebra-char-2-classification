import LieCharTwo.SectionWeights
import LieCharTwo.DirectionSquare
import LieCharTwo.DirectionRank

namespace LieCharTwo.SectionLines

open Module LinearMap FullEight SectionWeights

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} (p : Data T) (d : ∀ i, i ≠ 0 → finrank k (J T i) = 1)

omit [CharP k 2] in
theorem span {U : Submodule k L} (e : finrank k U = 1) {x : L} (m : x ∈ U) (n : x ≠ 0) : k ∙ x = U :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem.mpr m)
    ((finrank_span_singleton n).trans e.symm)

omit [CharP k 2] in
theorem scale {U : Submodule k L} (e : finrank k U = 1) (f : L →ₗ[k] k)
    {x y : L} (m : x ∈ U) (t : f x ≠ 0) (l : y ∈ U) : f x • y = f y • x := by
  rw [← span e m (fun u => t (by rw [u,map_zero]))] at l
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp l
  rw [map_smul,smul_eq_mul,smul_smul,mul_comm]

include d in
theorem plane (i j : Index n) (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)
    (x : L) (hx : x ∈ J T i) (y : L) (hy : y ∈ J T j) :
    p.χ i y • x + p.χ j x • y ∈ J T (i+j) := by
  obtain ⟨u,m,v,l,w,e,g⟩ := triangle p a b c
  have t := (J T (i+j)).smul_mem (p.χ i y * p.χ j x) w
  have h : p.χ i v • (p.χ i y • x + p.χ j x • y) ∈ J T (i+j) := by
    rw [smul_add,smul_comm (p.χ i v) (p.χ i y),smul_comm (p.χ i v) (p.χ j x),
      scale (d j b) (p.χ i) l g hy,← e,scale (d i a) (p.χ j) m (e.symm ▸ g) hx,
      smul_smul,smul_smul,mul_comm (p.χ j x),← smul_add]
    exact t
  have r := (J T (i+j)).smul_mem (p.χ i v)⁻¹ h
  rwa [inv_smul_smul₀ g] at r

include d in
theorem nonzero_eval {i j : Index n} (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)
    {x : L} (m : x ∈ J T i) (g : x ≠ 0) : p.χ j x ≠ 0 := by
  obtain ⟨t,l,h⟩ := cross p a b c
  rw [← span (d i a) m g] at l
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp l
  exact fun z => h (by rw [map_smul,z,smul_zero])

include d p in
theorem normalize {a : Index n} (na : a ≠ 0) :
    ∃ h : Index n → L, (∀ i, h i ∈ J T i) ∧ (∀ i, i ≠ 0 → h i ≠ 0) ∧
      (∀ i j, p.χ i (h j) = p.χ j (h i)) ∧ ∀ i j, h (i+j) = h i + h j := by
  obtain ⟨z,m,g⟩ := (Submodule.ne_bot_iff (J T a)).mp (by
    intro w; have f := d a na; rw [w,finrank_bot] at f; contradiction)
  have ex (i : Index n) : ∃ x ∈ J T i, (i ≠ 0 → x ≠ 0) ∧ p.χ a x = p.χ i z ∧ (i = a → x = z) := by
    by_cases b : i = a
    · subst i; exact ⟨z,m,fun _ => g,rfl,fun _ => rfl⟩
    by_cases e : i = 0
    · subst i
      have t := p.sum 0 0 z
      rw [zero_add] at t
      exact ⟨0,Submodule.zero_mem _,fun v => False.elim (v rfl),
        (map_zero _).trans (add_left_cancel ((add_zero (p.χ 0 z)).trans t)),fun v => False.elim (b v)⟩
    obtain ⟨w,r,l⟩ := cross p e na b
    have ne := nonzero_eval p d na e b.symm m g
    refine ⟨_,(J T i).smul_mem (p.χ i z / p.χ a w) r,fun _ =>
      smul_ne_zero (div_ne_zero ne l) (fun u => l (by rw [u,map_zero])),?_,fun v => False.elim (b v)⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ l]
  choose h memh nh u v using ex
  have e : h 0 = 0 := by have t := memh 0; rwa [SectionWeights.zero p,Submodule.mem_bot] at t
  have f (i j : Index n) : p.χ i (h j) = p.χ j (h i) := by
    have q (x : L) : p.χ 0 x = 0 := by
      have r := p.sum 0 0 x
      rw [zero_add] at r
      exact (add_left_cancel ((add_zero (p.χ 0 x)).trans r)).symm
    by_cases ni : i = 0
    · subst i; rw [q,e,map_zero]
    by_cases nj : j = 0
    · subst j; rw [e,map_zero,q]
    by_cases ia : i = a
    · subst i; rw [u,v a rfl]
    by_cases ja : j = a
    · subst j; rw [u,v a rfl]
    exact (DirectionSquare.symmetry (J T) p.χ twice d p.sum (diag p) (plane p d)
      ni nj na ia ja (memh i) (memh j) m (u i) (u j)
      (nonzero_eval p d ni na ia (memh i) (nh i ni))
      (nonzero_eval p d nj na ja (memh j) (nh j nj))).symm
  refine ⟨h,memh,nh,f,fun i j => ?_⟩
  have w (i) := sub T i (memh i)
  apply sub_eq_zero.mp
  apply p.sep _ (T.H.sub_mem (w _) (T.H.add_mem (w _) (w _)))
  intro l
  rw [map_sub,map_add,f l (i+j),p.sum,f i l,f j l,sub_self]

include d p in
theorem even [LieAlgebra.IsSimple k L] {a : Index n} (na : a ≠ 0) : Even (finrank k T.H) := by
  obtain ⟨h,m,g,s,_⟩ := normalize p d na
  have e : Submodule.span k (Set.range h) = T.H := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact sub T i (m i)
    rw [← total T]
    apply iSup_le
    intro i
    by_cases n : i = 0
    · rw [n,SectionWeights.zero p]; exact bot_le
    rw [← span (d i n) (m i) (g i n)]
    exact Submodule.span_singleton_le_iff_mem.mpr (Submodule.subset_span ⟨i,rfl⟩)
  rw [← e]
  apply DirectionRank.rank h p.χ s (fun i => diag p i _ (m i))
  intro x r; rw [e] at r; exact p.sep x r

end LieCharTwo.SectionLines
