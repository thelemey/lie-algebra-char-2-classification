import LieCharTwo.SpecialSection
import LieCharTwo.SpecialForms

namespace LieCharTwo.SpecialPoint

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilCoordinates
  PencilTwist PencilElimination SpecialShift SpecialPencil SpecialTorus

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I} (v : W i)
  (res : Note208.Result G h p) (hi : i ≠ 0) (b : Coeff G v)
  (kill : SpecialDerivation.Killed h p v)

omit [IsAlgClosed k] in
theorem cross (g : PencilLabels.Free i j l) :
    (label h p v b j l = 0 ↔ label h p v b l j = 0) ∧ (label h p v b j l = 1 → label h p v b l j ≠ 1) := by
  obtain ⟨na,nb,_,ab,_⟩ := PencilEdges.nonzero p g
  have t : label h p v b j l * p.β i j = label h p v b l j * p.β i l := by
    rw [label,label,p.sym l j]
    field_simp <;> ring
  constructor
  · constructor
    · intro a
      rw [a,zero_mul] at t
      exact (mul_eq_zero.mp t.symm).resolve_right nb
    intro a
    rw [a,zero_mul] at t
    exact (mul_eq_zero.mp t).resolve_right na
  intro x y
  rw [x,y,one_mul,one_mul] at t
  exact ab (by rw [t,twice (k := k)])

include kill in
theorem chart : Chart (SpecialGrading.move b s) i (SpecialPencil.op h p s v res hi b) (label h p v b) := by
  refine ⟨hi,fun _ ij => (SpecialGrading.regular b s h ij).2,?_,fun _ _ g => cross h p v b g,
    fun _ _ g => SpecialSection.ranks h p s v res hi b kill g⟩
  intro j l g x hx y
  rw [SpecialPencil.pencil h p s v res hi b g,hx,map_zero,LinearMap.zero_apply,mul_zero,add_zero]

include kill in
theorem data {t : L} (ht : Torus (SpecialGrading.move b s) i (SpecialPencil.op h p s v res hi b) t) :
    SpecialForms.Data (SpecialGrading.move b s) i (SpecialPencil.op h p s v res hi b) (label h p v b) t := by
  refine ⟨chart h p s v res hi b kill,ht,fun _ ij => (SpecialGrading.regular b s h ij).1,
    fun j => SpecialPencil.nil h p s v res hi b kill,?_,?_⟩
  · intro j l g
    exact ⟨(p.β i j ^ 2)⁻¹,inv_ne_zero (pow_ne_zero _ (p.nz _ _ (first g))),SpecialPencil.pencil h p s v res hi b g⟩
  intro j l g
  exact SpecialSection.test h p s v res hi b kill g (SpecialSection.split h p s v res hi b kill g).1

include s h hi in
theorem exists_rule (dim : finrank k (W 0) = 3) (gen : CentralGenerated.Generated W) :
    ∃ (V : I → Submodule k L) (U : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k) (t : L),
      U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ finrank k (V 0) = 3 ∧ SpecialForms.Data U i N d t ∧
      (∀ {a b c : I} (e : a+b = c) (x : V a) (y : V b),
        N c (SpecialRanks.mul U e x y) = SpecialRanks.mul U e (N a x) y + SpecialRanks.mul U e x (N b y)) ∧
      finrank k (LinearMap.range (N i)) = 4 ∧ ∀ x ∈ LinearMap.range (N i), U.sqr x = 0 := by
  obtain ⟨Y,F,a,q,e,u,d,_,r⟩ := Note208.note G h s dim gen
  obtain ⟨w,z⟩ := SpecialDerivation.choose a q r hi
  obtain ⟨c⟩ := SpecialShift.exists_coeff F w
  have t := chart a q u w r hi c z
  obtain ⟨j,ij⟩ := PencilLocal.other _ hi
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  have m := SpecialSection.central a q u w r hi c z g
  obtain ⟨x,hx,_⟩ := SpecialTorus.exists_unique _ t
  refine ⟨_,SpecialGrading.move c u,SpecialPencil.op a q u w r hi c,label a q w c,x,e,SpecialGrading.internal c u,
    (SpecialGrading.iso c u 0).finrank_eq.symm.trans d,data a q u w r hi c z hx,?_,m⟩
  intro j l r e x y
  exact Subtype.ext (SpecialDerivation.leibniz a q u w x y)

include s h hi in
theorem exists_data (dim : finrank k (W 0) = 3) (gen : CentralGenerated.Generated W) :
    ∃ (V : I → Submodule k L) (U : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k) (t : L),
      U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ finrank k (V 0) = 3 ∧ SpecialForms.Data U i N d t ∧
      finrank k (LinearMap.range (N i)) = 4 ∧ ∀ x ∈ LinearMap.range (N i), U.sqr x = 0 := by
  obtain ⟨V,U,N,d,t,e,u,m,a,_,r⟩ := exists_rule h s hi dim gen
  exact ⟨V,U,N,d,t,e,u,m,a,r⟩

include s h hi in
/-- At every prescribed nonzero index we obtain a toroidal element distinguishing
the three neighbors of rank two from the three of rank four. -/
theorem exists_torus (dim : finrank k (W 0) = 3) (gen : CentralGenerated.Generated W) :
    ∃ (V : I → Submodule k L) (U : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k),
      U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ finrank k (V 0) = 3 ∧ Chart U i N d ∧
      (∀ j, ∀ x, N j (N j x) = 0) ∧ finrank k (LinearMap.range (N i)) = 4 ∧
      (∀ x ∈ LinearMap.range (N i), U.sqr x = 0) ∧ ∃! t, Torus U i N t := by
  obtain ⟨V,U,N,d,_,eq,u,n,w,r,a⟩ := exists_data h s hi dim gen
  exact ⟨V,U,N,d,eq,u,n,w.chart,w.nil,r,a,SpecialTorus.exists_unique _ w.chart⟩

end LieCharTwo.SpecialPoint
