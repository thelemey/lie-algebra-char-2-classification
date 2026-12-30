import LieCharTwo.CentralSpace
import LieCharTwo.CentralTest

namespace LieCharTwo.CentralBlocks

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero CentralLie CentralSpace PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) {i j l : I}

def block (W : I → Submodule k L) (i j : I) := W j ⊔ W (i+j)

def outside (W : I → Submodule k L) (i j l : I) := block W i l ⊔ block W i (j+l)

variable (s : DirectSum.IsInternal W)

include s in
omit [FiniteDimensional k L] [CharP k 2] in
theorem disjoint {a b : I} (ab : a ≠ b) : Disjoint (W a) (W b) := by
  have t := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).1
  simpa using t.disjoint_biSup (y := {b}) (by simp [ab] : a ∉ ({b} : Set I))

omit [CharP k 2] in
theorem dim_add {S T : Submodule k L} (d : Disjoint S T) :
    finrank k ↥(S ⊔ T) = finrank k S + finrank k T := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [disjoint_iff.mp d,finrank_bot,add_zero] at a
  exact a

include G s in
omit [CharP k 2] in
theorem inner (ij : Pair i j) : finrank k (block W i j) = 16 := by
  have jr := (line ij rfl).1
  rw [block,dim_add (disjoint s jr.2.2),G.dim _ jr.1,G.dim _ jr.2.1]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 4096 in
theorem labels : ∀ i j l : I, PencilLabels.Free i j l → Pair i (j+l) ∧
    l ≠ i+l ∧ l ≠ j+l ∧ l ≠ i+(j+l) ∧ i+l ≠ j+l ∧ i+l ≠ i+(j+l) := by
  unfold PencilLabels.Free Pair
  decide +kernel

include G s in
omit [CharP k 2] in
theorem external (g : PencilLabels.Free i j l) : finrank k (outside W i j l) = 32 := by
  have t := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).1
  obtain ⟨ij,a,b,c,d,e⟩ := labels _ _ _ g
  have u : Disjoint (W l) (W (i+l) ⊔ block W i (j+l)) := by
    simpa only [block,iSup_insert,iSup_singleton] using t.disjoint_biSup (x := l) (y := {i+l,j+l,i+(j+l)}) (by simp [a,b,c])
  have v : Disjoint (W (i+l)) (block W i (j+l)) := by
    simpa only [block,iSup_insert,iSup_singleton] using t.disjoint_biSup (x := i+l) (y := {j+l,i+(j+l)}) (by simp [d,e])
  change finrank k ↥((W l ⊔ W (i+l)) ⊔ block W i (j+l)) = 32
  rw [sup_assoc,dim_add u,dim_add v,inner G s ij,G.dim _ (first (permute _ _ _ g).1).2.1,
    G.dim _ (plus (first (permute _ _ _ g).1)).1]

omit [FiniteDimensional k L] [CharP k 2] in
include G in
theorem shift (i j : I) {a : I} {x : L} (hx : x ∈ W a) : ∀ y ∈ block W i j, ⁅x,y⁆ ∈ block W i (a+j) := by
  apply CentralSpace.sum
  · intro y hy
    exact (le_sup_left : W (a+j) ≤ W (a+j) ⊔ W (i+(a+j))) (G.close _ _ _ hx _ hy)
  intro y hy
  have t := G.close _ _ _ hx _ hy
  rw [add_left_comm a i] at t
  exact (le_sup_right : W (i+(a+j)) ≤ W (a+j) ⊔ W (i+(a+j))) t

omit [FiniteDimensional k L] [CharP k 2] in
theorem swap (i j : I) : block W i (i+j) = block W i j := by
  rw [block,block,← add_assoc,PencilSwitch.cancel,zero_add,sup_comm]

omit [FiniteDimensional k L] [CharP k 2] in
include G in
theorem stays (j : I) {a : I} {x : L} (hx : x ∈ W a) (ha : a = 0 ∨ a = i) : Stable (block W i j) x := by
  have t := shift G i j hx
  rcases ha with rfl|rfl
  · rwa [zero_add] at t
  rwa [swap] at t

omit [FiniteDimensional k L] [CharP k 2] in
include G in
theorem out (j l : I) {a : I} {x : L} (hx : x ∈ W a) (ha : a = 0 ∨ a = i) :
    Stable (outside W i j l) x := by
  apply CentralSpace.sum
  · exact fun y hy => (le_sup_left : block W i l ≤ outside W i j l) (stays G l hx ha y hy)
  exact fun y hy => (le_sup_right : block W i (j+l) ≤ outside W i j l) (stays G _ hx ha y hy)

omit [FiniteDimensional k L] [CharP k 2] in
include G in
theorem cross (l : I) : ∀ x ∈ block W i j, Stable (outside W i j l) x := by
  have u (a : I) (ha : a = j ∨ a = i+j) (x : L) (hx : x ∈ W a) : Stable (outside W i j l) x := by
    have v := shift G i l hx
    have w := shift G i (j+l) hx
    rcases ha with rfl|rfl
    · rw [← add_assoc,PencilSwitch.cancel,zero_add] at w
      exact CentralSpace.sum _ (fun y hy => (le_sup_right : _ ≤ outside W i a l) (v y hy))
        (fun y hy => (le_sup_left : _ ≤ outside W i a l) (w y hy))
    rw [add_assoc,swap] at v
    rw [add_assoc,← add_assoc j j,PencilSwitch.cancel,zero_add,swap] at w
    exact CentralSpace.sum _ (fun y hy => (le_sup_right : _ ≤ outside W i j l) (v y hy))
      (fun y hy => (le_sup_left : _ ≤ outside W i j l) (w y hy))
  intro x hx y hy
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_lie]
  exact (outside W i j l).add_mem (u j (.inl rfl) _ hv y hy) (u _ (.inr rfl) _ hw y hy)

omit [FiniteDimensional k L] [CharP k 2] in
theorem scalar {a : L} (ha : a ∈ W 0) (e : G.χ i a = 0) (j : I) :
    ∀ y ∈ block W i j, ⁅a,y⁆ = G.χ j a • y := by
  intro y hy
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  rw [lie_add,G.act _ ha _ _ hv,G.act _ ha _ _ hw,G.add _ ha,e,zero_add,smul_add]

omit [FiniteDimensional k L] [CharP k 2] in
theorem central {a : L} (ha : a ∈ W 0) (e : G.χ i a = 0) (c : G.χ j a = 0) (l : I) :
    ∀ y ∈ outside W i j l, ⁅a,y⁆ = G.χ l a • y := by
  intro y hy
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  rw [lie_add,scalar G ha e _ v hv,scalar G ha e _ w hw,G.add _ ha,c,zero_add,smul_add]

end LieCharTwo.CentralBlocks
