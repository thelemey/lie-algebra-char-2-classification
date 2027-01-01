import LieCharTwo.AxisCover
import LieCharTwo.BinaryAgreement

namespace LieCharTwo.AxisAgree

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionGlue SectionIntrinsic SwitchAxis AxisLift AxisCover

variable (ni : i ≠ 0) (u : Axis T i) {v : Index n → L} (m : Family p v)
  (kill : ∀ x : T.X i, Thin (T.X i) x → ∀ y : L, ⁅F u x,⁅F u x,y⁆⁆ = 0)

include h ni m in
theorem distinct : ∃ j l, p.χ j (v i) ≠ 0 ∧ p.χ l (v i) ≠ 0 ∧ p.χ j (v i) ≠ p.χ l (v i) := by
  obtain ⟨j,nj,e⟩ := SectionEmbed.other h i
  obtain ⟨l,g⟩ := SectionEmbed.extend h ni nj e
  have t {a : Index n} (na : a ≠ 0) (e : i ≠ a) := SectionIntrinsic.nonzero p (m.mark i ni) ni na e
  have d : i ≠ j+l := fun w => g.2.2.2.2.2.2 (by rw [w,add_right_comm,SectionWeights.twice,zero_add])
  refine ⟨j,l,t nj e,t g.2.2.1 g.2.2.2.2.1,fun r => ?_⟩
  apply t (SectionWeights.nz g.2.2.2.2.2.1) d
  rw [p.sum,r,PencilElimination.twice (k := k)]

include h rows ni m kill in
theorem agree (dim : finrank k (Submodule.span k (Set.range v)) = 2) :
    ∃! z, z ∈ Submodule.span k (Set.range v) ∧ p.χ i z = 1 ∧
      ∀ j, shift p u z j ^ 2 = shift p u z j := by
  obtain ⟨g,mg,eg,_⟩ := AxisCover.pair p h rows ni u m kill i i
  let f := fun j => p.χ j (v i)
  let r := shift p u g
  have t (j) (s : k) : shift p u (g + s • v i) j = r j + s * f j := by
    unfold r f shift
    rw [map_add,map_add,map_smul,map_smul,diag p i _ (SectionIntrinsic.mem (m.mark i ni)),
      smul_zero,add_zero,smul_eq_mul,add_right_comm]
  have w : ∀ j l, ∃ s, BinaryAgreement.Hit f r j s ∧ BinaryAgreement.Hit f r l s := by
    intro j l
    obtain ⟨z,mz,ez,a,b⟩ := AxisCover.pair p h rows ni u m kill j l
    obtain ⟨s,rfl⟩ := coordinate p ni m dim mg eg mz ez
    rw [t] at a b
    exact ⟨s,a,b⟩
  obtain ⟨j,l,x,y,z⟩ := distinct p h ni m
  obtain ⟨s,a,b⟩ := BinaryAgreement.common f r w (fun i j => p.sum i j _) (AxisLift.add p u g)
    (a := j) (b := l) x y z
  have hv : v i ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨i,rfl⟩
  refine ⟨g+s • v i,⟨Submodule.add_mem _ mg (Submodule.smul_mem _ s hv),?_,?_⟩,?_⟩
  · rw [map_add,map_smul,diag p i _ (SectionIntrinsic.mem (m.mark i ni)),eg,smul_zero,add_zero]
  · intro j; rw [t]; exact a j
  rintro q ⟨mq,eq,l⟩
  obtain ⟨t',rfl⟩ := coordinate p ni m dim mg eg mq eq
  have d := b t' (fun j => by have e := l j; rw [t] at e; exact e)
  rw [d]

end LieCharTwo.AxisAgree
