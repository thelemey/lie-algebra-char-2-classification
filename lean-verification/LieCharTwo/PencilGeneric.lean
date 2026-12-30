import LieCharTwo.PencilOmega

namespace LieCharTwo.PencilGeneric

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilEdges PencilRange

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l r : I}

/-- The nonvanishing needed only at weights where the square has maximal rank. -/
def Visible (i j : I) := ∃ y : R p i, T.q i j (der p i y).val ≠ 0

def Good := ∀ i j, Pair i j → 4 ≤ finrank k (R p i) → Visible p i j

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

theorem both (ij : Pair i j) (il : Pair i l) (v : Visible p i j) (w : Visible p i l) :
    ∃ y : R p i, T.q i j (der p i y).val ≠ 0 ∧ T.q i l (der p i y).val ≠ 0 := by
  obtain ⟨y,hy⟩ := v
  obtain ⟨z,hz⟩ := w
  by_cases a : T.q i j (der p i z).val = 0
  · by_cases b : T.q i l (der p i y).val = 0
    · refine ⟨y+z,?_⟩
      have t (r) (ir : Pair i r) : form W T.χ i r (der p i y).val (der p i z).val = 0 :=
        PencilOmega.isotropic p d ir _ _
      rw [map_add,Submodule.coe_add,T.polar _ _ ij,T.polar _ _ il,t _ ij,t _ il,a,b,
        zero_add,add_zero,add_zero,add_zero]
      exact ⟨hy,hz⟩
    exact ⟨y,hy,b⟩
  exact ⟨z,a,hz⟩

theorem unit (ij : Pair i j) (good : Good p) :
    ∃ y : W i, M p i y = 0 ∧ T.q i j y ≠ 0 := by
  by_cases b : 4 ≤ finrank k (R p i)
  · obtain ⟨y,hy⟩ := good _ _ ij b
    exact ⟨_,kernel p d ij.1 (der p i y),hy⟩
  have t := (M p i).finrank_range_add_finrank_ker
  rw [d _ ij.1] at t
  unfold R at b
  exact PencilPolarization.witness (T.nd _ _ ij) (M p i) (by omega) (T.q i j) (T.polar _ _ ij)

theorem monotone (ij : Pair i j) (good : Good p) : finrank k (R p i) ≤ finrank k (R p (i+j)) := by
  have ji := PencilTwist.flip ij
  obtain ⟨y,hy,ny⟩ := unit p d ji good
  let f := (PencilTable.mul T ij rfl).flip y
  have incl : ∀ x ∈ R p i, f x ∈ R p (i+j) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨f x,Subtype.ext ?_⟩
    have t := derive p d ij x.property y.property
    rw [Q_val,Q_val,hy,Submodule.coe_zero,lie_zero,add_zero] at t
    exact (Q_val p (f x)).symm.trans t
  refine LinearMap.finrank_le_finrank_of_injective (f := f.restrict incl) ?_
  intro x v h
  have eq : ⁅(y : L),(x.val : L)⁆ = ⁅(y : L),(v.val : L)⁆ := by
    rw [PencilJacobi.symm (k := k) _ (x.val : L),PencilJacobi.symm (k := k) _ (v.val : L)]
    exact congrArg (fun w : R p (i+j) => (w.val : L)) h
  apply Subtype.ext
  apply Subtype.ext
  apply smul_right_injective L ny
  change T.q j i y • (x.val : L) = T.q j i y • (v.val : L)
  rw [← T.square _ _ ji,← T.square _ _ ji,eq]

theorem propagate (ij : Pair i j) (good : Good p) : finrank k (R p i) ≤ finrank k (R p j) := by
  have t := monotone p d (PencilTwist.flip (plus ij)) good
  rwa [(line ij rfl).2.2.2.2] at t

theorem small (good : Good p) : PencilSmall.Small p := by
  intro i hi
  by_contra! h
  obtain ⟨j,ij⟩ := other i hi
  obtain ⟨l,g⟩ := basis _ _ ij
  obtain ⟨_,il,_,_,_,rl,_⟩ := pairs i j l g
  have hj := h.trans (propagate p d ij good)
  have hl := h.trans (propagate p d il good)
  have li := PencilTwist.flip il
  have lr := PencilTwist.flip rl
  obtain ⟨y,hy⟩ := good _ _ (PencilTwist.flip ij) hj
  obtain ⟨z,hz,hz'⟩ := both p d li lr (good _ _ li hl) (good _ _ lr hl)
  have : Nontrivial (R p i) := Module.finrank_pos_iff.mp (by unfold R; omega : 0 < finrank k (R p i))
  exact PencilOmega.obstruction p d g y z hy hz hz'

theorem square_zero (good : Good p) (g : PencilLabels.Free i j l) : (N p i j l)^2 = 0 :=
  PencilSmall.all_planes p d (small p d good) g

theorem independent (good : Good p) (g : PencilLabels.Free i j l) : N p i j l = mainOp p i := by
  rw [← axis_eq p g]
  ext x
  exact congrArg Subtype.val (agree p d (first g) x (by rw [PencilSmall.zero p d (small p d good) (first g).1]; rfl))

theorem mixed (good : Good p) (ij : Pair i j) (x : W i) (y : W j) :
    mainOp p (i+j) (PencilTable.mul T ij rfl x y) =
      PencilTable.mul T ij rfl (mainOp p i x) y + PencilTable.mul T ij rfl x (mainOp p j y) := by
  obtain ⟨l,g⟩ := basis _ _ ij
  have t := PencilNormal.rule p g x y
  rwa [independent p d good g,independent p d good (permute _ _ _ g).2.1,
    independent p d good (permute _ _ _ g).2.2] at t

theorem diagonal (good : Good p) (hi : i ≠ 0) (j : I) (x y : W i) :
    T.χ j (⁅(mainOp p i x : L),(y : L)⁆ + ⁅(x : L),(mainOp p i y : L)⁆) = 0 := by
  have t (r) (ir : Pair i r) :
      (family T i).F r (mainOp p i x) y + (family T i).F r x (mainOp p i y) = 0 := by
    obtain ⟨l,g⟩ := basis _ _ ir
    rw [← independent p d good g,part_eq p ir,(PencilPart.paired T g _ _).adj,
      PencilElimination.twice (k := k)]
  rw [map_add]
  change (family T i).F j (mainOp p i x) y + (family T i).F j x (mainOp p i y) = 0
  by_cases h : i = j
  · subst j
    rw [(family T i).diag,(family T i).diag,add_zero]
  by_cases z : j = 0
  · subst j
    have e (a b : W i) : (family T i).F 0 a b = 0 := by
      have w := T.add i 0 0 a b
      rw [zero_add,PencilElimination.twice (k := k)] at w
      exact w
    rw [e,e,add_zero]
  exact t _ ⟨hi,z,h⟩

end LieCharTwo.PencilGeneric
