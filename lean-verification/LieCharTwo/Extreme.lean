import LieCharTwo.Note22
import LieCharTwo.ToralRank

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] {T : Frame k L 2} {d : ℕ}

/-- Only strictly upper triangular pairs of basis vectors are needed. -/
theorem dim_brackets (W : Submodule k L) (dim : finrank k W = d) :
    finrank k (brackets W) ≤ Fintype.card {p : Fin d × Fin d // p.1 < p.2} := by
  let e := Module.finBasisOfFinrankEq k W dim
  let F (p : {p : Fin d × Fin d // p.1 < p.2}) := ⁅(e p.val.1).val,(e p.val.2).val⁆
  let U := Submodule.span k (Set.range F)
  have sub : brackets W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have ex (v : L) (hv : v ∈ W) : (∑ i, e.repr ⟨v,hv⟩ i • (e i).val) = v := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg W.subtype (e.sum_repr ⟨v,hv⟩)
    change ⁅x,y⁆ ∈ U
    rw [← ex x hx,← ex y hy,sum_lie]
    apply U.sum_mem; intro i _; rw [smul_lie (R := k),lie_sum]; apply U.smul_mem
    apply U.sum_mem; intro j _; rw [lie_smul (R := k)]; apply U.smul_mem
    rcases lt_trichotomy i j with g | rfl | g
    · exact Submodule.subset_span ⟨⟨(i,j),g⟩,rfl⟩
    · simp
    · rw [swap_lie k]; exact Submodule.subset_span ⟨⟨(j,i),g⟩,rfl⟩
  exact (Submodule.finrank_mono sub).trans (finrank_range_le_card F)

variable [LieAlgebra.IsSimple k L]

theorem dim_zero_bound (hd : T.Full d) :
    finrank k T.H ≤ 2 * Fintype.card {p : Fin d × Fin d // p.1 < p.2} := by
  let a : Index 2 := ![1,0]
  have ha : a ≠ 0 := by decide
  have sub := Submodule.finrank_mono (split_H (T := T) ha one_ne_zero (by decide))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (T.J a) (T.J 1)
  have b (i : Index 2) (hi : i ≠ 0) : finrank k (T.J i) ≤ Fintype.card {p : Fin d × Fin d // p.1 < p.2} :=
    dim_brackets (T.X i) (hd.2 i hi)
  have ba := b a ha
  have bb := b 1 one_ne_zero
  omega

variable [IsAlgClosed k]

/-- The non-extreme cases have dimension at most 24. -/
theorem full_eight (T : Frame k L 2) (rank : HasRank k L 2) (big : 24 < finrank k L) :
    T.Full 8 := by
  obtain ⟨d,h,hd⟩ := (T.note22 rank).2.1
  have e := T.dim_full hd
  have g := dim_zero_bound hd
  norm_num at e
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [show Fintype.card {p : Fin 1 × Fin 1 // p.1 < p.2} = 0 by decide] at g; omega
  · rw [show Fintype.card {p : Fin 2 × Fin 2 // p.1 < p.2} = 1 by decide] at g; omega
  · rw [show Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 by decide] at g; omega
  · exact hd

end LieCharTwo.Frame

namespace LieCharTwo.Model
open Module LinearMap
universe u
variable {k : Type u} [Field k] [CharP k 2] [IsAlgClosed k]

/-- For the numerical row of §4 one self-centralizing two-torus suffices.
The multiplicity and zero-space conclusions hold for every maximal torus. -/
theorem row26 {A : Model k} (dim : A.dim = 26) {T : Frame k A.V 2}
    (self : T.SelfCentralizing) : A.Row2 8 2 26 := by
  have rank := self.hasRank
  have big : 24 < finrank k A.V := by change 24 < A.dim; omega
  refine ⟨rank,dim,?_,?_⟩
  · have eq := (T.restricted_iff_big rank (T.full_eight rank big)).mpr (by decide)
    change finrank k (envelope k A.V).toSubmodule = 26
    rw [eq,LinearMap.finrank_range_of_inj simple_ad_injective]
    exact dim
  intro S
  have full := S.full_eight rank big
  refine ⟨full,?_⟩
  have e := S.dim_full full
  change finrank k A.V = 26 at dim
  norm_num at e
  omega

end LieCharTwo.Model
