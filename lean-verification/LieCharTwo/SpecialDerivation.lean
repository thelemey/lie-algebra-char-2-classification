import LieCharTwo.SpecialGrading
import LieCharTwo.Note207

namespace LieCharTwo.SpecialDerivation

open Module FanoDirections PencilTable PencilLocal PencilNormal PencilSwitch PencilTwist
  PencilElimination SpecialShift

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I} (v : W i)

def Killed := ∀ x : W i, mainOp p i x = 0 → G.sqr ((x : L) + ⁅(v : L),(x : L)⁆) = 0

theorem choose (res : Note208.Result G h p) (hi : i ≠ 0) : ∃ v : W i, Killed h p v := by
  obtain ⟨j,ij⟩ := other _ hi
  obtain ⟨u,_,_,e⟩ := SpecialVector.choose G h p res ij
  exact ⟨u,fun x hx => (e ⟨x,hx⟩).2.2⟩

variable (res : Note208.Result G h p) (hi : i ≠ 0) (kill : Killed h p v)

include res hi in
theorem commute : ⁅(v : L),(mainOp p i v : L)⁆ = 0 := by
  obtain ⟨j,ij⟩ := other _ hi
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  obtain ⟨_,eq,_,H,_,_,_,_,row⟩ := res _ _ _ g
  have t := (PencilIsotropic.paired p ij).next v
  rw [axis_eq p g,PencilZero.unique G h p g] at t
  have kx := LinearMap.mem_ker.mp (show mainOp p i v ∈ LinearMap.ker (mainOp p i) by
    rw [← eq]; exact LinearMap.mem_range_self _ _)
  rw [PencilJacobi.symm (k := k),(row _ kx).1 v,show form W G.χ i j (mainOp p i v) v = 0 from t,zero_smul]

noncomputable def delta : End k L := Note207.total G h p s + LieAlgebra.ad k L (mainOp p i v)

omit [IsAlgClosed k] in
theorem delta_val (x : L) : delta h p s v x = Note207.total G h p s x + ⁅(mainOp p i v : L),x⁆ := rfl

theorem leibniz (x y : L) : delta h p s v ⁅x,y⁆ = ⁅delta h p s v x,y⁆ + ⁅x,delta h p s v y⁆ := by
  rw [delta_val,delta_val,delta_val,Note207.leibniz,leibniz_lie,add_lie,lie_add,add_add_add_comm]

include res hi kill in
theorem nil (x : L) : delta h p s v (delta h p s v x) = 0 := by
  have nw : Note207.total G h p s (mainOp p i v) = 0 := by rw [← Note207.value G h p s v,Note207.nil]
  have t := kill (mainOp p i v) (Subtype.ext ((Note207.value G h p s _).symm.trans nw))
  rw [commute h p v res hi,add_zero] at t
  rw [delta_val,delta_val,map_add,Note207.nil,zero_add,Note207.leibniz,nw,zero_lie,zero_add,
    lie_add,← G.restricted,t,zero_lie,add_zero,twice (k := k)]

variable (b : Coeff G v)

omit [IsAlgClosed k] in
theorem belong {x : L} (hx : x ∈ W j) : ⁅(v : L),⁅(mainOp p i v : L),x⁆⁆ ∈ W j := by
  have t := G.close _ _ _ v.property _ (G.close _ _ _ (mainOp p i v).property _ hx)
  rwa [← add_assoc,PencilSwitch.cancel,zero_add] at t

include res hi in
theorem formula {x : L} (hx : x ∈ W j) :
    delta h p s v (transform b j x) = transform b j
      (Note207.total G h p s x + (a b j)⁻¹ • ⁅(v : L),⁅(mainOp p i v : L),x⁆⁆) := by
  have rel : G.χ (i+j) (G.sqr v) * (a b j)⁻¹ = b.c j := by
    rw [G.add _ (G.tor _ _ v.property),show G.χ i (G.sqr v) = 0 from self G v.property,zero_add,
      ← b.eq,← div_eq_mul_inv,div_eq_iff (show a b j ≠ 0 from b.nz j)]
    unfold SpecialShift.a
    ring
  have e := commute h p v res hi
  have f : ⁅(mainOp p i v : L),⁅(v : L),x⁆⁆ = ⁅(v : L),⁅(mainOp p i v : L),x⁆⁆ := by
    rw [leibniz_lie (v : L) (mainOp p i v : L),e,zero_lie,zero_add]
  rw [delta_val,SpecialShift.value,SpecialShift.value,map_add,map_smul,Note207.leibniz,Note207.value,
    lie_add,lie_smul,f,smul_add,lie_add,lie_smul,second (G := G) (G.close _ _ _ (mainOp p i v).property _ hx),
    smul_smul,smul_smul,mul_inv_cancel₀ (show a b j ≠ 0 from b.nz j),one_smul,mul_comm _ (G.χ _ _),rel]
  unfold SpecialShift.a
  linear_combination (norm := module) twice (k := k) ⁅(mainOp p i v : L),x⁆

include res hi in
theorem preserve {x : L} (hx : x ∈ SpecialGrading.spaces b s j) : delta h p s v x ∈ SpecialGrading.spaces b s j := by
  obtain ⟨y,hy,rfl⟩ := SpecialGrading.lift b s hx
  rw [formula h p s v res hi b hy]
  exact SpecialGrading.mem b s ((W j).add_mem (Note207.preserve G h p s hy) ((W j).smul_mem _ (belong h p v hy)))

include res hi in
theorem center (x : W i) : delta h p s v (SpecialGrading.iso b s i x) =
    (SpecialGrading.iso b s i (mainOp p i x) : L) := by
  have t := G.act _ (PencilSwitch.same G (mainOp p i v).property x.property) _ _ v.property
  rw [diag G (mainOp p i v).property x.property,zero_smul] at t
  rw [SpecialGrading.image,SpecialGrading.image,formula h p s v res hi b x.property,
    PencilJacobi.symm (k := k) (v : L) ⁅(mainOp p i v : L),(x : L)⁆,t,smul_zero,add_zero,Note207.value]

include res hi in
theorem tor {x : L} (hx : x ∈ SpecialGrading.spaces b s 0) : delta h p s v x = 0 := by
  obtain ⟨y,hy,rfl⟩ := SpecialGrading.lift b s hx
  rw [formula h p s v res hi b hy,Note207.tor G h p s hy,PencilJacobi.symm (k := k) (mainOp p i v : L) y,
    G.act _ hy _ _ (mainOp p i v).property,lie_smul,commute h p v res hi,smul_zero,smul_zero,zero_add,map_zero]

end LieCharTwo.SpecialDerivation
