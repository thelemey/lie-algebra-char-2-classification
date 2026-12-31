import LieCharTwo.SectionIntrinsic
import LieCharTwo.DirectionGlue

namespace LieCharTwo.SectionGlue

open Module LinearMap SectionWeights FullEight FanoDirections SectionCut
  SectionRadical SectionChart SectionLine SectionSquare

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsAlgClosed k] {n : ℕ} {T : Frame k L n} (p : Data T) (h : 3 < n)
  (rows : ∀ U : I →+ Index n, Function.Injective U → Note215.Row p U 2)
  {i j : Index n}

open SectionIntrinsic

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem scaled {v : L} (m : Mark T i v) (r : k) (nr : r ≠ 0) : Mark T i (r • v) := by
  obtain ⟨x,a,b,y,c,f⟩ := m.2.2
  exact ⟨SectionIntrinsic.scale m.1 rfl nr,smul_ne_zero nr m.2.1,x,a,b,r • y,
    (T.X i).smul_mem _ c,by rw [lie_smul,f]⟩

variable (v : Index n → L) (m : ∀ i, i ≠ 0 → Mark T i (v i))

include m in
theorem normalize {Q : Type*} [LieRing Q] [LieAlgebra k Q] [FiniteDimensional k Q]
    {U : I →+ Index n} (d : Chart p U Q) (w : I) (nw : w ≠ 0) :
    ∃ r : k, r ≠ 0 ∧ ∀ j, r * p.χ (U j) (v (U w)) = d.b.β w j := by
  obtain ⟨x,_,l,e⟩ := direction d nw
  obtain ⟨t,z,g⟩ := SectionIntrinsic.compare (m _ (SectionImage.nz U d.inj nw)) l
  exact ⟨t⁻¹,inv_ne_zero z,fun j => by rw [g,map_smul,smul_eq_mul,inv_mul_cancel_left₀ z,e]⟩

include h rows m in
theorem local_data (ni : i ≠ 0) : DirectionGlue.Local v p.χ i := by
  intro j l nj ne nl f
  obtain ⟨U,inj,x,y,w,z⟩ := SectionEmbed.through h ni nj ne.symm l
  obtain ⟨d⟩ := SectionChart.make p U inj (rows U inj)
  have nw : w ≠ 0 := fun u => nl (by rw [← z,u,map_zero])
  obtain ⟨r,nr,o⟩ := normalize p v m d a (by decide)
  obtain ⟨s,_,q⟩ := normalize p v m d b (by decide)
  obtain ⟨t,_,e⟩ := normalize p v m d w nw
  refine ⟨r,s,t,nr,?_,?_,?_⟩
  · rw [← x,← y,o,q,d.b.sym]
  · rw [← x,← z,o,e,d.b.sym]
  rw [← y,← z,q,e,d.b.sym]

structure Family (p : Data T) (u : Index n → L) : Prop where
  zero : u 0 = 0
  mark : ∀ i, i ≠ 0 → Mark T i (u i)
  add : ∀ i j, u (i+j) = u i + u j
  sym : ∀ i j, p.χ j (u i) = p.χ i (u j)

include h rows in
theorem family : ∃ u, Family p u := by
  have t : ∀ i, ∃ x, (i = 0 → x = 0) ∧ (i ≠ 0 → Mark T i x) := by
    intro i
    by_cases z : i = 0
    · exact ⟨0,fun _ => rfl,fun a => (a z).elim⟩
    obtain ⟨x,g⟩ := exists_mark p h rows z
    exact ⟨x,fun a => (z a).elim,fun _ => g⟩
  choose v u m using t
  obtain ⟨r,s,n,_,_⟩ := Note215.axes h
  have cross : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → p.χ j (v i) ≠ 0 :=
    fun i j a b e => SectionIntrinsic.nonzero p (m _ a) a b e
  have z := u 0 rfl
  have f := local_data p h rows v m n
  have sub : Submodule.span k (Set.range v) ≤ T.H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases a : i = 0
    · rw [a,z]; exact T.H.zero_mem
    exact SectionWeights.sub T i (SectionIntrinsic.mem (m i a))
  have sep := fun x (l : x ∈ Submodule.span k (Set.range v)) => p.sep x (sub l)
  exact ⟨DirectionGlue.h v p.χ r,by rw [DirectionGlue.h,z,smul_zero],
    fun i a => scaled (m i a) _ (DirectionGlue.nonzero v p.χ r n cross i),
    DirectionGlue.add v p.χ r n z cross p.sum f sep, DirectionGlue.symmetry v p.χ r n z cross p.sum f⟩

end LieCharTwo.SectionGlue
