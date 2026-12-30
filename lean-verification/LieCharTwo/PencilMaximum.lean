import LieCharTwo.PencilGeneric

namespace LieCharTwo.PencilMaximum

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilRange PencilGeneric

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l : I}

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

omit [IsAlgClosed k] in
theorem cube (hi : i ≠ 0) (large : 4 ≤ finrank k (R p i)) : mainOp p i ^ 3 ≠ 0 := by
  obtain ⟨l,g⟩ := basis _ _ (picked hi)
  have t := PencilPart.paired T g (p.β i l / p.β i (pick i)) (p.β i (pick i)^2)
  rw [← part_eq p (picked hi),← axis_eq p g] at t
  change PencilChains.Paired _ (mainOp p i) at t
  unfold R M at large
  have nz : mainOp p i ^ 2 ≠ 0 := by
    intro h
    rw [h,LinearMap.range_zero,finrank_bot] at large
    omega
  intro z
  have a := PencilChains.drop t nz z 1 (by decide)
  have r : LinearMap.range (mainOp p i) ≤ LinearMap.ker (mainOp p i ^ 2) := by
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun z x
  have b := Submodule.finrank_mono r
  have c := (mainOp p i ^ 2).finrank_range_add_finrank_ker
  rw [d _ hi] at c
  rw [pow_one,show (1:ℕ)+1=2 from rfl] at a
  omega

omit d [IsAlgClosed k] [CharP k 2] [FiniteDimensional k L] in
theorem hom (T : Table W) (ij : Pair i j) (c : k) (x : W i) : T.q i j (c • x) = c^2 * T.q i j x := by
  have := T.full j ij.2.1
  obtain ⟨y,hy⟩ := exists_ne (0 : W j)
  have ne : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
  apply smul_left_injective k ne
  change T.q i j (c • x) • (y : L) = (c^2 * T.q i j x) • (y : L)
  rw [← T.square _ _ ij,Submodule.coe_smul_of_tower,smul_lie,smul_lie,lie_smul,
    T.square _ _ ij,sq,mul_smul,mul_smul]

omit d [IsAlgClosed k] [CharP k 2] [FiniteDimensional k L] in
theorem origin (T : Table W) (ij : Pair i j) : T.q i j 0 = 0 := by
  simpa using hom T ij 0 0

def support : Set (I × I) := {e | Pair e.1 e.2 ∧ Visible p e.1 e.2}

theorem empty (good : Good p) : support p = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ ⟨ij,y,hy⟩
  obtain ⟨v,rfl⟩ := onto p y
  apply hy
  change T.q i j (mainOp p i (M p i v)) = 0
  rw [PencilSmall.zero p d (small p d good) ij.1,LinearMap.zero_apply,map_zero,origin T ij]

omit d in
theorem maximize (P : ∀ {V : I → Submodule k L}, Table V → Prop)
    (start : P T) (dims : ∀ {V : I → Submodule k L} (U : Table V), P U → ∀ i, i ≠ 0 → finrank k (V i) = 8)
    (step : ∀ {V : I → Submodule k L} {U : Table V} (b : Base U), P U → ∀ i j, Pair i j →
      4 ≤ finrank k (R b i) → ¬Visible b i j →
      ∃ (V' : I → Submodule k L) (U' : Table V') (b' : Base U'), P U' ∧ support b ⊆ support b' ∧ Visible b' i j) :
    Good p := by
  let S : Set (Set (I × I)) := {s | ∃ (V : I → Submodule k L) (U : Table V) (b : Base U), P U ∧ s = support b}
  have initial : support p ∈ S := ⟨W,T,p,start,rfl⟩
  obtain ⟨s,⟨⟨V,U,b,hb,rfl⟩,max⟩⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite _) ⟨_,initial⟩
  have good : Good b := by
    intro i j ij big
    by_contra v
    obtain ⟨V',U',b',h',incl,vis⟩ := step b hb i j ij big v
    have t : support b' ∈ S := ⟨_,_,_,h',rfl⟩
    exact v ((show support b' ⊆ support b from max t incl) (show (i,j) ∈ support b' from ⟨ij,vis⟩)).2
  intro i j ij big
  by_contra v
  obtain ⟨V',U',b',h',incl,vis⟩ := step p start i j ij big v
  have t : support b' ∈ S := ⟨_,_,_,h',rfl⟩
  have inc : support b ⊆ support b' := by rw [empty b (dims U hb) good]; exact Set.empty_subset _
  have z : support b' ⊆ support b := max t inc
  rw [empty b (dims U hb) good] at z
  exact z (show (i,j) ∈ support b' from ⟨ij,vis⟩)

end LieCharTwo.PencilMaximum
