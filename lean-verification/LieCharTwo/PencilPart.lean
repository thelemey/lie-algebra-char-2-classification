import LieCharTwo.PencilTable
import LieCharTwo.PencilChains

namespace LieCharTwo.PencilPart

open Module FanoDirections PencilLabels PencilCoordinates PencilTable PencilChains

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] {W : I → Submodule k L} (T : Table W) {i j l : I}

noncomputable def part (i j l : I) (t c : k) := c • (op (family T i) j l - t • 1)

theorem paired (h : PencilLabels.Free i j l) (t c : k) :
    Paired ((family T i).F j) (part T i j l t c) := by
  have alt (r : I) (x : W i) : (family T i).F r x x = 0 := by
    change T.χ r ⁅(x : L),(x : L)⁆ = 0
    rw [lie_self,map_zero]
  refine ⟨(family T i).nd _ (first h),alt j,?_,?_⟩
  · intro x
    simp [part,eval _ (first h),alt]
  · intro x y
    simp [part,adjoint _ (first h)]

variable [IsAlgClosed k]

theorem nil (h : PencilLabels.Free i j l) {t : k} (ht : (op (family T i) j l).HasEigenvalue t)
    (c : k) : IsNilpotent (part T i j l t c) := by
  obtain ⟨n,hn⟩ := nilpotent T h ht
  exact ⟨n,by rw [part,smul_pow,hn,smul_zero]⟩

theorem eight (h : PencilLabels.Free i j l) (dim : finrank k (W i) = 8) {t : k}
    (ht : (op (family T i) j l).HasEigenvalue t) (c : k) :
    let N := part T i j l t c
    N^4 = 0 ∧ (N^2 = 0 ∨ (finrank k (LinearMap.range (N^2)) = 2 ∧ N^3 = 0) ∨
      finrank k (LinearMap.range (N^2)) = 4) := by
  have p := paired T h t c
  have n := nil T h ht c
  exact ⟨fourth p n dim.le,or_iff_not_imp_left.mpr (dichotomy p n dim)⟩

end LieCharTwo.PencilPart
