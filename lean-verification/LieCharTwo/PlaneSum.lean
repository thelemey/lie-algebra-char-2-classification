import LieCharTwo.PlaneIntersection

namespace LieCharTwo.PlaneSum

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} (p : Data T) {i j : Index n}
  (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)
  [FiniteDimensional k L] [IsAlgClosed k]
  {l : Index n} (d : l ≠ 0) (u : l ≠ i) (v : l ≠ j)

open PlaneIntersection

include p a b c d u v in
theorem exchange {x : L} (m : x ∈ J T i) (r : x ∈ J T j) (z : p.χ l x ≠ 0) :
    J T i ⊔ J T j = J T i ⊔ J T l := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply sup_le le_sup_left
    rw [PlaneIntersection.split p d b v r z]
    exact sup_le (inf_le_left.trans le_sup_right)
      ((Submodule.span_singleton_le_iff_mem.mpr m).trans le_sup_left)
  rw [size p a b c,size p a d u.symm]

include p a b c d u v in
theorem cover {x : L} (m : x ∈ J T i) (r : x ∈ J T j) (z : p.χ l x ≠ 0)
    (s : Index n) : J T s ≤ J T i ⊔ J T j := by
  by_cases ns : s = 0
  · rw [ns,SectionWeights.zero p]; exact bot_le
  by_cases si : s = i
  · rw [si]; exact le_sup_left
  by_cases sj : s = j
  · rw [sj]; exact le_sup_right
  by_cases e : p.χ s x = 0
  · have ne : s ≠ l := fun g => z (by rwa [← g])
    rw [exchange p a b c d u v m r z]
    obtain ⟨y,t,g⟩ := SectionWeights.cross p a ns si.symm
    let w := y - (p.χ l y / p.χ l x) • x
    have q : w ∈ J T i := (J T i).sub_mem t ((J T i).smul_mem _ m)
    have h : p.χ l w = 0 := by
      unfold w; rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ z,sub_self]
    have f : p.χ s w ≠ 0 := by unfold w; rwa [map_sub,map_smul,e,smul_zero,sub_zero]
    rw [exchange p a d u.symm ns si ne q (contain p d a u q h) f]
    exact le_sup_right
  rw [exchange p a b c ns si sj m r e]
  exact le_sup_right

variable [LieAlgebra.IsSimple k L]

include p a b c in
theorem total (rank : 2 ≤ finrank k (J T i)) : T.H = J T i ⊔ J T j := by
  have g : J T i ⊓ J T j ≠ ⊥ := by
    intro w
    have t := drop p b a c.symm
    rw [inf_comm,w,finrank_bot] at t
    omega
  obtain ⟨x,⟨m,r⟩,nx⟩ := (Submodule.ne_bot_iff _).mp g
  have m' := SectionWeights.sub T i m
  have nz : ¬ ∀ s, p.χ s x = 0 := fun h => nx (p.sep _ m' h)
  obtain ⟨l,z⟩ := not_forall.mp nz
  have d : l ≠ 0 := by
    rintro rfl
    have h := p.sum 0 0 x
    rw [zero_add] at h
    exact z (add_left_cancel ((add_zero (p.χ 0 x)).trans h)).symm
  have il : l ≠ i := fun e => z (e.symm ▸ diag p i _ m)
  have jl : l ≠ j := fun e => z (e.symm ▸ diag p j _ r)
  apply le_antisymm _ (sup_le (SectionWeights.sub T i) (SectionWeights.sub T j))
  rw [← SectionWeights.total T]
  exact iSup_le (cover p a b c d il jl m r z)

include p a b c in
theorem hyperplane (rank : 2 ≤ finrank k (J T i)) :
    finrank k T.H = finrank k (J T i) + 1 ∧ J T i = T.H ⊓ ker (p.χ i) := by
  constructor
  · rw [total p a b c rank,size p a b c]
  apply le_antisymm (le_inf (SectionWeights.sub T i) (fun x m => diag p i x m))
  rintro x ⟨m,t⟩
  rw [total p a b c rank] at m
  obtain ⟨y,g,z,h,rfl⟩ := Submodule.mem_sup.mp m
  rw [mem_ker,map_add,diag p i _ g,zero_add] at t
  exact (J T i).add_mem g (contain p a b c h t)

include p a b c in
theorem dimensions (rank : 2 ≤ finrank k (J T i)) :
    finrank k T.H = finrank k (J T i) + 1 ∧
    finrank k L = finrank k (J T i) + 1 + (2^n-1)*8 := by
  have t := (hyperplane p a b c rank).1
  exact ⟨t,by rw [T.dim_full p.full,t]⟩

include p a b c in
theorem two (rank : finrank k (J T i) = 2) :
    finrank k T.H = 3 ∧ finrank k L = 8*2^n - 5 := by
  obtain ⟨h,m⟩ := dimensions p a b c rank.ge
  have u : 0 < (2:ℕ)^n := pow_pos (by decide) _
  omega

end LieCharTwo.PlaneSum
