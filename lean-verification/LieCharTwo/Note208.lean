import LieCharTwo.CentralGenerated
import LieCharTwo.CentralPath

namespace LieCharTwo.Note208

open Module CentralGenerated CentralPath FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

def Maximal := ∀ {V : I → Submodule k L} (U : Grading V) (r : Regular U) (b : Base (table U r)),
  U.sqr = G.sqr → DirectSum.IsInternal V → pairs G h p ⊆ pairs U r b → pairs U r b ⊆ pairs G h p

variable (m : Maximal G h p)

include m s in
theorem unit (ij : Pair i j) : ∃ x, mainOp p i x = 0 ∧ (table G h).q i j x ≠ 0 := by
  by_cases z : mainOp p i = 0
  · have a := (mainOp p i).finrank_range_add_finrank_ker
    rw [G.dim i ij.1] at a
    have b : finrank k (LinearMap.range (mainOp p i)) = 0 := by rw [z,LinearMap.range_zero,finrank_bot]
    exact PencilPolarization.witness (h _ _ ij) (mainOp p i) (by omega) _ ((table G h).polar _ _ ij)
  have t : Seen G h p i j := by
    by_contra miss
    obtain ⟨V,U,r,b,eq,d,sub,v⟩ := CentralPath.gain G h p s ij z miss
    exact miss (m U r b eq d sub (show (i,j) ∈ pairs U r b from ⟨ij,v⟩)).2
  obtain ⟨x,hx⟩ := t
  refine ⟨_,?_,hx⟩
  exact LinearMap.mem_ker.mp ((CentralRank.rank G h p s ij.1 z).2 ▸
    (LinearMap.mem_range_self (mainOp p i) x) : mainOp p i x ∈ LinearMap.ker (mainOp p i))

include m s in
theorem propagate (ij : Pair i j) (z : mainOp p j = 0) : mainOp p i = 0 := by
  have ir := PencilTwist.flip (plus ij)
  obtain ⟨y,hy,ny⟩ := unit G h p s m (plus ij)
  apply LinearMap.ext
  intro x
  have e := mixed p G.dim (good G h p) ir x y
  have t : mainOp p (i+(i+j)) = 0 := by rwa [(line ij rfl).2.2.2.2]
  rw [t,LinearMap.zero_apply,hy,map_zero,add_zero] at e
  have b : ⁅(y : L),(mainOp p i x : L)⁆ = 0 := by
    rw [PencilJacobi.symm (k := k)]
    exact congrArg Subtype.val e.symm
  have a := (table G h).square _ _ (plus ij) y (mainOp p i x)
  rw [b,lie_zero] at a
  exact Subtype.ext ((smul_eq_zero.mp a.symm).resolve_left ny)

include m s in
theorem active (start : ∃ r, r ≠ 0 ∧ mainOp p r ≠ 0) (hi : i ≠ 0) : mainOp p i ≠ 0 := by
  obtain ⟨r,hr,nr⟩ := start
  intro z
  by_cases e : r = i
  · exact nr (e.symm ▸ z)
  exact nr (propagate G h p s m ⟨hr,hi,e⟩ z)

def Result := ∀ i j l, PencilLabels.Free i j l →
  finrank k (LinearMap.range (mainOp p i)) = 4 ∧
  LinearMap.range (mainOp p i) = LinearMap.ker (mainOp p i) ∧
  (∃ x ∈ LinearMap.range (mainOp p i), (table G h).q i j x ≠ 0) ∧
  ∃ H ∈ W 0, G.χ i H = 0 ∧ G.χ j H = 1 ∧ G.χ l H = p.β i l / p.β i j ∧
    ∀ x : W i, mainOp p i x = 0 →
      (∀ y : W i, ⁅(x : L),(y : L)⁆ = form W G.χ i j x y • H) ∧
      G.sqr x = (table G h).q i j x • G.sqr H

include s in
theorem result (nz : ∀ i, i ≠ 0 → mainOp p i ≠ 0) : Result G h p := by
  intro i j l g
  have t := CentralRank.rank G h p s (first g).1 (nz _ (first g).1)
  exact ⟨t.1,t.2,PlaneNorm.nonzero G h p (first g)
    (fun r hr => (CentralRank.rank G h p s hr (nz r hr)).1),
    CentralRank.direction G h p s g (nz _ (first g).1)⟩

omit [IsAlgClosed k] [CharP k 2] in
include G s in
theorem total : finrank k L = finrank k (W 0) + ∑ _i ∈ Finset.univ.erase (0 : I), (8 : ℕ) := by
  have e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) s).finrank_eq
  rw [← e,Module.finrank_directSum,← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : I))]
  congr 1
  exact Finset.sum_congr rfl fun i hi => G.dim i (Finset.mem_erase.mp hi).1

include s h in
theorem maximize : ∃ (V : I → Submodule k L) (U : Grading V) (r : Regular U) (b : Base (table U r)),
    U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ Maximal U r b := by
  let S : Set (Set (I × I)) := {a | ∃ (V : I → Submodule k L) (U : Grading V) (r : Regular U)
    (b : Base (table U r)), U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ a = pairs U r b}
  obtain ⟨b⟩ := exists_base (table G h)
  have t : pairs G h b ∈ S := ⟨W,G,h,b,rfl,s,rfl⟩
  obtain ⟨a,⟨⟨V,U,r,p,e,u,rfl⟩,max⟩⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite _) ⟨_,t⟩
  exact ⟨V,U,r,p,e,u,fun {Y} F v q hq d sub => max (show pairs F v q ∈ S from ⟨Y,F,v,q,hq.trans e,d,rfl⟩) sub⟩

include m s in
theorem at_max (dim : finrank k (W 0) = 3) (gen : Generated W) : Result G h p :=
  result G h p s fun _ hi => active G h p s m (CentralGenerated.start G h p dim gen) hi

include s h in
theorem note (dim : finrank k (W 0) = 3) (gen : Generated W) :
    ∃ (V : I → Submodule k L) (U : Grading V) (r : Regular U) (b : Base (table U r)),
    U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ finrank k (V 0) = 3 ∧ Maximal U r b ∧ Result U r b := by
  obtain ⟨V,U,r,b,eq,d,m⟩ := maximize G h s
  have dt : finrank k (V 0) = 3 := by
    have e := (total U d).symm.trans (total G s)
    exact (Nat.add_right_cancel e).trans dim
  refine ⟨V,U,r,b,eq,d,dt,m,result U r b d (fun _ hi => active U r b d m ?_ hi)⟩
  by_contra! z
  have empty : pairs U r b = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ ⟨ij,y,hy⟩
    exact hy (by rw [z i ij.1,LinearMap.zero_apply,origin _ ij])
  obtain ⟨p⟩ := exists_base (table G h)
  obtain ⟨i,hi,ni⟩ := CentralGenerated.start G h p dim gen
  obtain ⟨j,ij⟩ := other i hi
  have none {Y : I → Submodule k L} (F : Grading Y) (v : Regular F) (q : Base (table F v))
      (e : F.sqr = G.sqr) (u : DirectSum.IsInternal Y) : ¬Seen F v q i j := by
    have sub := m F v q (e.trans eq.symm) u (by rw [empty]; exact Set.empty_subset _)
    rw [empty] at sub
    exact fun a => sub (show (i,j) ∈ pairs F v q from ⟨ij,a⟩)
  obtain ⟨Y,F,v,q,e,u,_,a⟩ := CentralPath.gain G h p s ij ni (none G h p rfl s)
  exact none F v q e u a

end LieCharTwo.Note208
