import LieCharTwo.FullEight

namespace LieCharTwo.SectionWeights

open Module LinearMap FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

theorem twice (i : Index n) : i+i = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) (i j)

theorem nz {i j : Index n} (h : i ≠ j) : i+j ≠ 0 := fun t => h (add_right_cancel (t.trans (twice j).symm))

theorem back (i j : Index n) : i + (i+j) = j := by rw [← add_assoc,twice,zero_add]

def J (T : Frame k L n) (i : Index n) : Submodule k L :=
  Submodule.span k {z : L | ∃ x ∈ T.X i, ∃ y ∈ T.X i, ⁅x,y⁆ = z}

variable {T : Frame k L n} (p : Data T) {i j : Index n} {x y : L}

theorem mem (hx : x ∈ T.X i) (hy : y ∈ T.X i) : ⁅x,y⁆ ∈ J T i := Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

theorem sub (T : Frame k L n) (i : Index n) : J T i ≤ T.H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact T.same_mem_H hx hy

theorem total [LieAlgebra.IsSimple k L] (T : Frame k L n) : (⨆ i, J T i) = T.H := by
  refine le_antisymm (iSup_le (sub T)) ((FrameDiagonal.generated T).trans ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,x,y,rfl⟩
  exact le_iSup (J T) i (mem x.property y.property)

include p in
theorem zero : J T 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have t := p.sum 0 0 x
  rw [zero_add] at t
  have u : p.χ 0 x = 0 := (add_left_cancel ((add_zero (p.χ 0 x)).trans t)).symm
  change ⁅x,y⁆ = 0
  rw [p.act _ hx 0 _ hy,u,zero_smul]

theorem diag (i : Index n) : ∀ x ∈ J T i, p.χ i x = 0 := by
  suffices h : J T i ≤ ker (p.χ i) from fun _ m => h m
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact diagonal p hx hy

theorem cross (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j) : ∃ t ∈ J T i, p.χ j t ≠ 0 := by
  obtain ⟨x,h,nx⟩ := nonzero p a
  obtain ⟨y,g,e⟩ := witness p ⟨a,b,c⟩ h nx
  exact ⟨_,mem h g,e⟩

include p in
theorem mixed (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j) :
    ∃ x ∈ T.X i, ∃ y ∈ T.X j, ⁅x,y⁆ ≠ 0 := by
  by_contra! h
  obtain ⟨x,m,nx⟩ := nonzero p a
  obtain ⟨y,g,d,nd,f⟩ := p.pairs i j a b c x m nx
  obtain ⟨w,r,nw⟩ := nonzero p b
  have t := f w r
  rw [lie_lie,h y g w r,h x m w r,lie_zero,lie_zero,sub_zero] at t
  exact smul_ne_zero nd nw t.symm

theorem triangle (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j) :
    ∃ u ∈ J T i, ∃ v ∈ J T j, u+v ∈ J T (i+j) ∧ p.χ j u = p.χ i v ∧ p.χ i v ≠ 0 := by
  obtain ⟨x,hx,y,hy,e⟩ := mixed p a b c
  have h := T.bracket_mem hx hy
  have ne : i+j ≠ i := fun g => b (add_left_cancel (g.trans (add_zero _).symm))
  obtain ⟨w,hw,g⟩ := witness p ⟨nz c,a,ne⟩ h e
  have r := T.bracket_mem hy hw
  have s := T.bracket_mem hx hw
  rw [add_left_comm,twice,add_zero] at r
  rw [back] at s
  have m := mem hx r
  have l := mem hy s
  have z : ⁅⁅x,y⁆,w⁆ = ⁅x,⁅y,w⁆⁆ + ⁅y,⁅x,w⁆⁆ := by
    rw [lie_lie,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (double_zero k _)]
  have t := mem h hw
  rw [z] at t g
  have d := diag p _ _ t
  rw [p.sum,map_add,map_add,diag p i _ m,diag p j _ l,zero_add,add_zero] at d
  rw [map_add,diag p i _ m,zero_add] at g
  refine ⟨_,m,_,l,t,?_,g⟩
  exact add_left_cancel (d.trans (PencilElimination.twice (k := k) (p.χ i ⁅y,⁅x,w⁆⁆)).symm)

end LieCharTwo.SectionWeights
