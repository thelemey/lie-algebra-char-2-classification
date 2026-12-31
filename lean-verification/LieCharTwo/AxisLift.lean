import LieCharTwo.AxisChart
import LieCharTwo.SectionGlue

namespace LieCharTwo.AxisLift

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionKernel SwitchAxis

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n} [IsAlgClosed k]
  (d : Chart p U Q) {i j : I} (ni : i ≠ 0) (u : Axis T (U i))

open SectionGlue SectionIntrinsic

def shift (p : Data T) {b : Index n} (u : Axis T b) (x : L) (j : Index n) :=
  p.χ j x + u.c j * p.χ b x

theorem add (p : Data T) {b : Index n} (u : Axis T b) (x : L) (j l : Index n) :
    shift p u x (j+l) = shift p u x j + shift p u x l := by
  simp only [shift,p.sum,u.add,add_mul]; ac_rfl

variable {v : Index n → L} (m : Family p v)

include m in
theorem line (j : I) (nj : j ≠ 0) : ∃ x ∈ Submodule.span k (Set.range v),
    ∀ l, p.χ (U l) x = d.b.β j l := by
  obtain ⟨x,_,a,g⟩ := SectionLine.direction d nj
  obtain ⟨t,z,w⟩ := SectionIntrinsic.compare (m.mark _ (SectionImage.nz U d.inj nj)) a
  refine ⟨x,?_,g⟩
  have q := Submodule.smul_mem (Submodule.span k (Set.range v)) t⁻¹
    (Submodule.subset_span (show v (U j) ∈ Set.range v from ⟨_,rfl⟩))
  rwa [w,inv_smul_smul₀ z] at q

variable (kill : ∀ x : T.X (U i), Thin (T.X (U i)) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0)

include m ni kill d in
theorem section_point :
    ∃ z ∈ Submodule.span k (Set.range v), p.χ (U i) z = 1 ∧
      ∀ r, shift p u z (U r) ^ 2 = shift p u z (U r) := by
  obtain ⟨j,l,g,b⟩ := AxisChart.binary d ni u kill
  obtain ⟨x,hx,f⟩ := line d m i ni
  obtain ⟨y,hy,r⟩ := line d m j g.2.1
  let z := (d.b.β i j)⁻¹ • (y + u.c (U j) • x)
  let a := fun s => shift p u z (U s)
  have n := d.b.nz _ _ (PencilCoordinates.first g)
  have val (s) : p.χ (U s) z = (d.b.β i j)⁻¹ * (d.b.β j s + u.c (U j) * d.b.β i s) := by
    simp only [z,map_add,map_smul,f,r,smul_eq_mul]
  have h : p.χ (U i) z = 1 := by rw [val,d.b.diag,d.b.sym j i,mul_zero,add_zero,inv_mul_cancel₀ n]
  refine ⟨z,Submodule.smul_mem _ _ (Submodule.add_mem _ hy (Submodule.smul_mem _ _ hx)),h,?_⟩
  have vi : a i = 1 := by unfold a shift; rw [h,u.fixed,zero_mul,add_zero]
  have vj : a j = 0 := by
    unfold a shift
    rw [h,mul_one,val,d.b.diag,zero_add,mul_comm (u.c (U j)),inv_mul_cancel_left₀ n,
      PencilElimination.twice (k := k)]
  have vl : a l = d.b.β j l / d.b.β i j + u.c (U l) + u.c (U j) * (d.b.β i l / d.b.β i j) := by
    unfold a shift
    rw [h,val]
    ring
  have wi : a i ^ 2 = a i := by rw [vi,one_pow]
  have wj : a j ^ 2 = a j := by rw [vj,zero_pow (by decide : 2 ≠ 0)]
  have wl : a l ^ 2 = a l := by
    rw [vl]
    rcases b with b|b <;> rw [b] <;> simp
  have sum (s t) (u₁ : a s ^ 2 = a s) (u₂ : a t ^ 2 = a t) : a (s+t)^2 = a (s+t) := by
    have e : a (s+t) = a s + a t := by unfold a; rw [map_add,add]
    rw [e,CharTwo.add_sq,u₁,u₂]
  intro s
  rcases PencilZero.span _ _ _ g s with e|e|e|e|e|e|e|e <;> rw [e]
  · simpa only [PencilSwitch.cancel] using sum _ _ wi wi
  · exact wi
  · exact wj
  · exact wl
  · exact sum _ _ wi wj
  · exact sum _ _ wi wl
  · exact sum _ _ wj wl
  exact sum _ _ wi (sum _ _ wj wl)

end LieCharTwo.AxisLift
