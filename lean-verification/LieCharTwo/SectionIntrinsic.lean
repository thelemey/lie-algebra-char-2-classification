import LieCharTwo.SectionLine
import LieCharTwo.SectionSquare
import LieCharTwo.SectionEmbed

namespace LieCharTwo.SectionIntrinsic

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

def Mark (T : Frame k L n) (i : Index n) (v : L) :=
  Line (T.X i) v ∧ v ≠ 0 ∧ ∃ x ∈ T.X i, Thin (T.X i) x ∧ ∃ y ∈ T.X i, ⁅x,y⁆ = v

omit [FiniteDimensional k L] [IsAlgClosed k] [CharP k 2] in
theorem scale {v w : L} {X : Submodule k L} (a : Line X v) {t : k}
    (b : w = t • v) (z : t ≠ 0) : Line X w := by
  intro x m e y l
  obtain ⟨r,g⟩ := a x m e y l
  exact ⟨r/t,by rw [b,smul_smul,div_mul_cancel₀ _ z,g]⟩

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem mem {v : L} (a : Mark T i v) : v ∈ J T i := by
  obtain ⟨x,m,_,y,l,rfl⟩ := a.2.2
  exact SectionWeights.mem m l

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem compare {v w : L} (a : Mark T i v) (b : Line (T.X i) w) : ∃ t : k, t ≠ 0 ∧ v = t • w := by
  obtain ⟨x,m,e,y,l,u⟩ := a.2.2
  obtain ⟨t,g⟩ := b _ m e _ l
  exact ⟨t,fun z => a.2.1 (by rw [← u,g,z,zero_smul]),u.symm.trans g⟩

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem nonzero {v : L} (a : Mark T i v) (ni : i ≠ 0) (nj : j ≠ 0) (e : i ≠ j) :
    p.χ j v ≠ 0 := by
  obtain ⟨x,m,t,y,l,u⟩ := a.2.2
  have n : x ≠ 0 := fun f => a.2.1 (by rw [← u,f,zero_lie])
  obtain ⟨z,r,b⟩ := FullEight.witness p ⟨ni,nj,e⟩ m n
  obtain ⟨s,w⟩ := a.1 _ m t _ r
  exact fun q => b (by rw [w,map_smul,q,smul_zero])

include rows h in
theorem exists_mark (ni : i ≠ 0) : ∃ v, Mark T i v := by
  obtain ⟨j,nj,e⟩ := SectionEmbed.other h i
  obtain ⟨U,inj,u,_,_⟩ := SectionEmbed.through h ni nj e j
  obtain ⟨d⟩ := SectionChart.make p U inj (rows U inj)
  have na : a ≠ 0 := by decide
  obtain ⟨w,_,v,_⟩ := direction d na
  obtain ⟨x,m,t,n⟩ := SectionLine.witness d na
  rw [u] at m t v
  obtain ⟨y,l,b⟩ := FullEight.witness p ⟨ni,nj,e⟩ m n
  have z : ⁅x,y⁆ ≠ 0 := fun q => b (by rw [q,map_zero])
  obtain ⟨s,w'⟩ := v _ m t _ l
  exact ⟨_,scale v w' (fun g => z (by rw [w',g,zero_smul])),z,x,m,t,y,l,rfl⟩

include rows h in
theorem kernel (ni : i ≠ 0) :
    ∃ D : End k (T.X i), range D = ker D ∧ finrank k (ker D) = 4 ∧
      (∀ x : T.X i, Thin (T.X i) x ↔ x ∈ ker D) ∧
      ∀ x y : T.X i, x ∈ ker D → y ∈ ker D → ⁅(x : L),(y : L)⁆ = 0 := by
  obtain ⟨j,nj,e⟩ := SectionEmbed.other h i
  obtain ⟨U,inj,u,_,_⟩ := SectionEmbed.through h ni nj e j
  obtain ⟨d⟩ := SectionChart.make p U inj (rows U inj)
  have na : a ≠ 0 := by decide
  rw [← u]
  have c := SectionKernel.criterion d na
  have t := SectionKernel.image d na
  exact ⟨_,t.1,t.2,c,fun x y m l => SectionKernel.abelian d na x y ((c x).mpr m) ((c y).mpr l)⟩

end LieCharTwo.SectionIntrinsic
