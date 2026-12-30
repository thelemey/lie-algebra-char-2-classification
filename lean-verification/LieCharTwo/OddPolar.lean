import LieCharTwo.BracketPlanes

namespace LieCharTwo.OddPolar

open Module SparsePairs BracketPlanes
open PairMinor (F plus times val val_plus val_times)

def swap : F → F := ![1,0,3,2,5,4,7,6]

def polar (g : Block) (i j : F) := plus (coefficient g (i,j) 0) (times 5 (coefficient g (i,j) 1))

def first (i : Fin 4) : F := ⟨i.val,by omega⟩

theorem inj : ∀ i j, swap (first i) = swap (first j) → i = j := by decide +kernel

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

include hz in
theorem inv : val z 5 = z⁻¹ := by
  have t := val_times z hz 5 2
  exact eq_inv_of_mul_eq_one_left (show val z 5 * z = 1 from t.symm)

noncomputable def form (g : Block) : Matrix F F k := Matrix.of fun i j =>
  vector z g (i,j) 0 + z⁻¹ * vector z g (i,j) 1

include hz in
theorem rank (g : Block) (h : ∀ i j, polar g i j = if i.val < 4 ∧ j = swap i then 5 else 0) :
    (form z g).rank = 4 := by
  let w := fun i : Fin 4 => (Pi.basisFun k F) (swap (first i))
  have t : LinearIndependent k w := (Pi.basisFun k F).linearIndependent.comp _ (fun _ _ => inj _ _)
  have rows (i : F) : (form z g).row i = if i.val < 4 then val z 5 • (Pi.basisFun k F) (swap i) else 0 := by
    funext j
    have e := congrArg (val z) (h i j)
    rw [polar,val_plus,val_times z hz] at e
    change val z (coefficient g (i,j) 0) + z⁻¹ * val z (coefficient g (i,j) 1) = _
    rw [← inv z hz,e]
    by_cases a : i.val < 4 <;> by_cases b : j = swap i <;>
      simp [a,b,Pi.basisFun_apply,show val z 0 = 0 from rfl]
  have eq : Submodule.span k (Set.range (form z g).row) = Submodule.span k (Set.range w) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [rows]; split_ifs with a
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨i.val,a⟩ : Fin 4)))
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have a : (form z g).row (first i) ∈ Submodule.span k (Set.range (form z g).row) :=
        Submodule.subset_span (Set.mem_range_self _)
      rw [rows,ite_eq_left (show (first i).val < 4 from i.isLt)] at a
      exact (Submodule.smul_mem_iff _ (nonzero z hz 5 (by decide))).mp a
  rw [← Matrix.finrank_span_range_row,eq,finrank_span_eq_card t,Fintype.card_fin]

variable {L : Type*} [LieRing L] [LieAlgebra k L]

def image (U : Submodule k L) := Submodule.span k {x | ∃ u ∈ U, ∃ v ∈ U, ⁅u,v⁆ = x}

omit [CharP k 2] in
theorem span (v : F → L) : image (Submodule.span k (Set.range v)) =
    Submodule.span k (Set.range fun u : F × F => ⁅v u.1,v u.2⁆) := by
  let S := Submodule.span k (Set.range fun u : F × F => ⁅v u.1,v u.2⁆)
  unfold image
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change ⁅x,y⁆ ∈ S
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j,rfl⟩ := hw
        exact Submodule.subset_span (Set.mem_range_self (i,j))
      | zero => simp
      | add u w _ _ a b => rw [lie_add]; exact S.add_mem a b
      | smul c u _ a => rw [lie_smul]; exact S.smul_mem c a
    | zero => simp
    | add u w _ _ a b => rw [add_lie]; exact S.add_mem a b
    | smul c u _ a => rw [smul_lie]; exact S.smul_mem c a
  · apply Submodule.span_mono
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨v i,Submodule.subset_span (Set.mem_range_self i),v j,Submodule.subset_span (Set.mem_range_self j),rfl⟩

end LieCharTwo.OddPolar
