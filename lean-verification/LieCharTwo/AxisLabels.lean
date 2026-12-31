import LieCharTwo.AxisTorus

namespace LieCharTwo.AxisLabels

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionKernel SwitchAxis

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ} {T : Frame k L n}
  {p : Data T} {U : I →+ Index n} [IsAlgClosed k]
  (d : Chart p U Q) {i j : I} (ni : i ≠ 0) (u : Axis T (U i))

open SectionGlue AxisLift AxisChart

variable {l : I} {v : Index n → L} (m : Family p v)
  (dim : finrank k (Submodule.span k (Set.range v)) = 2)
  {z : L} (h : z ∈ Submodule.span k (Set.range v)) (e : p.χ (U i) z = 1)

include m dim h e in
theorem label (g : PencilLabels.Free i j l) :
    SpecialPencil.label d.regular d.b (axis d ni u) (coeff d ni u) j l =
      shift p u z (U l) + shift p u z (U j) * (d.b.β i l / d.b.β i j) := by
  obtain ⟨y,r,a⟩ := AxisLift.line d m j g.2.1
  let c := (d.b.β i j)⁻¹
  have n := d.b.nz _ _ (PencilCoordinates.first g)
  have f : p.χ (U i) (c • y) = 1 := by
    unfold c; rw [map_smul,a,d.b.sym j i,smul_eq_mul,inv_mul_cancel₀ n]
  have ix := SectionImage.nz U d.inj ni
  obtain ⟨t,t'⟩ := AxisCover.coordinate p ix m dim (Submodule.smul_mem _ c r) f h e
  obtain ⟨s,w,b⟩ := SectionGlue.normalize p v m d i ni
  have q : p.χ (U l) (v (U i)) = p.χ (U j) (v (U i)) * (d.b.β i l / d.b.β i j) := by
    apply mul_left_cancel₀ w
    rw [← mul_assoc,b,b,mul_div_cancel₀ _ n]
  have zj : p.χ (U j) z = t * p.χ (U j) (v (U i)) := by
    rw [t',map_add,map_smul,map_smul,a,d.b.diag,smul_zero,zero_add,smul_eq_mul]
  have zl : p.χ (U l) z = d.b.β j l / d.b.β i j +
      t * (p.χ (U j) (v (U i)) * (d.b.β i l / d.b.β i j)) := by
    rw [t',map_add,map_smul,map_smul,a,q,smul_eq_mul,smul_eq_mul]
    unfold c; ring
  change d.b.β j l / d.b.β i j + u.c (U l) + u.c (U j) * (d.b.β i l / d.b.β i j) = _
  rw [shift,shift,e,zl,zj,mul_one,mul_one,add_mul]
  generalize d.b.β j l / d.b.β i j = A
  generalize d.b.β i l / d.b.β i j = B
  linear_combination -(t * p.χ (U j) (v (U i)) * B) *
    (show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2)

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem bit {x : k} : x^2 = x ↔ x = 0 ∨ x = 1 := by
  rw [← sub_eq_zero,pow_two,show x*x-x = x*(x-1) by ring,mul_eq_zero,sub_eq_zero]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem binary {a b c : k} (x : a^2 = a) (y : b^2 = b) (n : c ≠ 0) (o : c ≠ 1) :
    (b + a*c = 0 ∨ b + a*c = 1) ↔ a = 0 := by
  rw [← bit,CharTwo.add_sq,y,mul_pow,x,add_right_inj]
  constructor
  · intro l
    by_contra v
    exact (bit.mp (mul_left_cancel₀ v l)).elim n o
  intro l; rw [l,zero_mul,zero_mul]

end LieCharTwo.AxisLabels
