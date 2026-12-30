import LieCharTwo.PencilJacobi
import LieCharTwo.PencilPolarization

namespace LieCharTwo.PencilSmall

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilEdges PencilJacobi

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l : I} {x y z : L}

def Small : Prop := ∀ i, i ≠ 0 → finrank k (LinearMap.range (M p i)) < 4

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8) (s : Small p)
include d s

omit [IsAlgClosed k] in
theorem gap (hi : i ≠ 0) :
    finrank k (LinearMap.range (M p i)) < finrank k (LinearMap.ker (M p i)) := by
  have t := (M p i).finrank_range_add_finrank_ker
  rw [d i hi] at t
  have r := s i hi
  omega

theorem cube (hi : i ≠ 0) (hx : x ∈ W i) : D p i (Q p i x) = 0 := by
  have h := picked hi
  obtain ⟨l,g⟩ := basis _ _ h
  have t := (PencilPart.eight T g (d i hi) (p.label _ _ _ h) (p.β i (pick i)^2)).2
  rw [← part_eq p h,← axis_eq p g, (powers p d h).1,(powers p d h).2] at t
  have e : mainOp p i * M p i = 0 := by
    rcases t with a|a|a
    · rw [a,mul_zero]
    · exact a.2
    · exact ((s i hi).ne a).elim
  simpa only [mul_apply_eq_comp,← D_val,← Q_val,LinearMap.zero_apply,Submodule.coe_zero] using
    congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hx⟩ : W i))

theorem quiet (ij : Pair i j) (hx : x ∈ W i) (hy : y ∈ W j) (v : Q p j y = 0) :
    ⁅Q p i x,D p j y⁆ = 0 := by
  have e := cube p d s (plus ij).1 (close T ij hx hy)
  rw [derive p d ij hx hy,v,lie_zero,add_zero,derivK p d ij (image p hx) hy
    (kill p d ij.1 hx) v,cube p d s ij.1 hx,zero_lie,zero_add] at e
  exact e

theorem reduce (g : PencilLabels.Free i j l) (hx : x ∈ W i) (hy : y ∈ W j) (hz : z ∈ W l)
    (hy₀ : Q p j y = 0) (hz₀ : Q p l z = 0) :
    path p i j l (Q p i x) y z = edges p i j l • ⁅⁅Q p i x,y⁆,z⁆ := by
  have ij := first g
  have t := quiet p d s (pairs i j l g).2.2.2.2.2.1 (close T ij hx hy) hz hz₀
  rw [derive p d ij hx hy,hy₀,lie_zero,add_zero] at t
  rw [path,cube p d s ij.1 hx,smul_zero,add_zero,quiet p d s ij hx hy hy₀,zero_lie,
    t,smul_zero,smul_zero,add_zero,add_zero,smul_lie,smul_lie]

theorem four (g : PencilLabels.Free i j l) (hx : x ∈ W i) (hy : y ∈ W j) (hz : z ∈ W l)
    (hy₀ : Q p j y = 0) (hz₀ : Q p l z = 0) :
    edges p i j l • ⁅⁅Q p i x,y⁆,z⁆ = edges p i l j • ⁅⁅Q p i x,z⁆,y⁆ := by
  rw [← reduce p d s g hx hy hz hy₀ hz₀,← reduce p d s (permute _ _ _ g).1 hx hz hy hz₀ hy₀]
  exact six p d g hx hy hz hy₀ hz₀

def right (k : Type*) [Field k] [LieAlgebra k L] (y : L) : End k L where
  toFun x := ⁅x,y⁆
  map_add' _ _ := add_lie _ _ _
  map_smul' _ _ := smul_lie _ _ _

omit d s [IsAlgClosed k] [FiniteDimensional k L] in
theorem square (T : Table W) (ji : Pair j i) (y : W j) (hx : x ∈ W i) :
    right k y.val (right k y.val x) = T.q j i y • x := by
  change ⁅⁅x,y.val⁆,y.val⁆ = _
  rw [PencilJacobi.symm (k := k) x y.val,PencilJacobi.symm (k := k) _ y.val]
  exact T.square _ _ ji y ⟨x,hx⟩

theorem five (g : PencilLabels.Free i j l) (hx : x ∈ W i) (nx : Q p i x ≠ 0)
    (y : W j) (hy : M p j y = 0) :
    p.β i j ^ 2 * T.q j (i+l) y = (p.β i j + p.β j l)^2 * T.q j i y := by
  obtain ⟨ij,il,_,_,jr,_⟩ := pairs i j l g
  have li := PencilTwist.flip il
  obtain ⟨z,hz,nz⟩ := PencilPolarization.witness (T.nd _ _ li) (M p l) (gap p d s li.1)
    (T.q l i) (T.polar _ _ li)
  have t : Q p j y.val = 0 := by rw [Q_val,hy,Submodule.coe_zero]
  have w : Q p l z.val = 0 := by rw [Q_val,LinearMap.mem_ker.mp hz,Submodule.coe_zero]
  have ne : right k z.val (Q p i x) ≠ 0 := by
    intro h
    have e := square T li z (image p hx)
    rw [h,map_zero] at e
    exact smul_ne_zero nz nx e.symm
  have g' : PencilLabels.Free (i+j) j l := by
    rw [add_comm]
    exact (permute _ _ _ (permute _ _ _ g).2.1).2.2
  have e := four p d s g' (close T ij hx y.property) y.property z.property t w
  rw [derive p d ij hx y.property,t,lie_zero,add_zero] at e
  obtain ⟨na,nb,nc,ab,ac,bc,abc⟩ := nonzero p g
  apply (PencilCoefficients.comparison na nb nc ab ac bc abc).mp
  apply (PencilEdges.read p i j l _ _).mp
  exact PencilPolarization.compare (right k y.val) (right k y.val) (right k y.val) (right k y.val)
    (right k z.val) (right k z.val) _ ne (square T (PencilTwist.flip ij) y (image p hx))
    (square T jr y (close T il (image p hx) z.property)) (four p d s g hx y.property z.property t w) e

/-- No common-rank hypothesis. If no square has rank four, every square vanishes. -/
theorem zero (hi : i ≠ 0) : M p i = 0 := by
  obtain ⟨j,ij⟩ := other i hi
  obtain ⟨l,g⟩ := basis i j ij
  have ji := PencilTwist.flip ij
  have g' := (planes j i l (permute _ _ _ g).2.1).1
  have jr := (pairs i j l g).2.2.2.2.1
  have e : (N p j i (i+l))^2 = M p j := by rw [← axis_eq p g',(powers p d ji).1]
  apply LinearMap.ext
  intro v
  by_contra h
  have nv : Q p i v.val ≠ 0 := by rw [Q_val]; exact fun t => h (Subtype.ext t)
  obtain ⟨_,_,nc,_,ac,_⟩ := nonzero p g
  apply PencilPolarization.exclude (N p j i (i+l)) ((family T j).F i) ((family T j).F (i+l))
    (T.nd _ _ ji) (by rw [e]; exact gap p d s ji.1) (T.q j i) (T.q j (i+l))
    (T.polar _ _ ji) (T.polar _ _ jr) nc ac
  · intro x y
    rw [PencilNormal.read p ji,p.add,p.sym j i]
  · intro y hy
    rw [e] at hy
    exact five p d s g v.property nv y (LinearMap.mem_ker.mp hy)

theorem all_planes (g : PencilLabels.Free i j l) : (N p i j l)^2 = 0 := by
  rw [← axis_eq p g,(powers p d (first g)).1,zero p d s (first g).1]

end LieCharTwo.PencilSmall
