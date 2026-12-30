import LieCharTwo.PencilLocal
import LieCharTwo.PencilElimination

namespace LieCharTwo.PencilJacobi

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilEdges PencilElimination

variable {k L : Type*} [Field k] [ch : CharP k 2] [LieRing L] [al : LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l : I} {x y z : L}

omit [FiniteDimensional k L] in
include ch al in
theorem symm (x y : L) : ⁅x,y⁆ = ⁅y,x⁆ := by
  have t := lie_skew x y
  exact t.symm.trans (neg_eq_of_add_eq_zero_right (twice (k := k) ⁅y,x⁆))

omit [FiniteDimensional k L] in
include ch al in
theorem jac (x y z : L) : ⁅⁅x,y⁆,z⁆ + ⁅⁅x,z⁆,y⁆ = ⁅x,⁅y,z⁆⁆ := by
  rw [leibniz_lie x y z,symm (k := k) y ⁅x,z⁆]

omit [FiniteDimensional k L] ch in
theorem close (T : Table W) (ij : Pair i j) (hx : x ∈ W i) (hy : y ∈ W j) : ⁅x,y⁆ ∈ W (i+j) :=
  T.close _ _ ij ⟨x,hx⟩ ⟨y,hy⟩

theorem image (hx : x ∈ W i) : Q p i x ∈ W i :=
  (Q_val p ⟨x,hx⟩).symm ▸ (M p i ⟨x,hx⟩).property

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

theorem kill (hi : i ≠ 0) (hx : x ∈ W i) : Q p i (Q p i x) = 0 := by
  have t := DFunLike.congr_fun (vanish p d hi) (⟨x,hx⟩ : W i)
  simpa only [mul_apply_eq_comp,← Q_val,LinearMap.zero_apply,Submodule.coe_zero] using
    congrArg Subtype.val t

theorem derivK (ij : Pair i j) (hx : x ∈ W i) (hy : y ∈ W j)
    (a : Q p i x = 0) (b : Q p j y = 0) :
    D p (i+j) ⁅x,y⁆ = ⁅D p i x,y⁆ + ⁅x,D p j y⁆ := by
  have e : Q p (i+j) ⁅x,y⁆ = 0 := by rw [derive p d ij hx hy,a,b,zero_lie,lie_zero,add_zero]
  rw [← onK p d (line ij rfl).2.1 (close T ij hx hy) e,plane p ij hx hy,
    onK p d ij hx a,onK p d (PencilTwist.flip ij) hy b]

noncomputable def delta (i j l : I) (x y z : L) :=
  act p (i+j+l) i ⁅⁅x,y⁆,z⁆ + ⁅⁅act p i (j+l) x,y⁆,z⁆ + ⁅⁅x,D p j y⁆,z⁆ + ⁅⁅x,y⁆,D p l z⁆

theorem symmetric (g : PencilLabels.Free i j l) (hx : x ∈ W i) (hy : y ∈ W j) (hz : z ∈ W l)
    (b : Q p j y = 0) (c : Q p l z = 0) : delta p i j l x y z = delta p i l j x z y := by
  obtain ⟨_,_,jl,il,_⟩ := pairs i j l g
  apply add_right_cancel (b := delta p i l j x z y)
  rw [twice (k := k)]
  unfold delta
  rw [add_assoc i j l,add_assoc i l j,add_comm l j]
  have t := plane p il hx (close T jl hy hz)
  have e : Q p (j+l) ⁅y,z⁆ = 0 := by rw [derive p d jl hy hz,b,c,zero_lie,lie_zero,add_zero]
  rw [onK p d (PencilTwist.flip il) (close T jl hy hz) e,derivK p d jl hy hz b c,lie_add] at t
  have t₀ := congrArg (act p (i+(j+l)) i) (jac (k := k) x y z)
  rw [map_add,t] at t₀
  linear_combination (norm := abel) t₀ + jac (k := k) (act p i (j+l) x) y z + jac (k := k) x (D p j y) z + jac (k := k) x y (D p l z) +
    twice (k := k) ⁅act p i (j+l) x,⁅y,z⁆⁆ + twice (k := k) ⁅x,⁅D p j y,z⁆⁆ + twice (k := k) ⁅x,⁅y,D p l z⁆⁆

def a (i j l : I) := (u p (i+j) i l + u p (i+j+l) l i)^2

def b (i j l : I) := (u p (i+j+l) l i)^2

noncomputable def path (i j l : I) (x y z : L) :=
  ⁅⁅edges p i j l • x + (edges p i j l)^2 • D p i x,y⁆,z⁆ +
  a p i j l • ⁅⁅x,D p j y⁆,z⁆ + b p i j l • ⁅⁅x,y⁆,D p l z⁆

set_option maxHeartbeats 800000 in
theorem expand (g : PencilLabels.Free i j l) (hx : x ∈ W i) (hy : y ∈ W j) (hz : z ∈ W l)
    (hy₀ : Q p j y = 0) (hz₀ : Q p l z = 0) :
    delta p i j l x y z = path p i j l (Q p i x) y z := by
  obtain ⟨e,f,h⟩ := planes i j l g
  have ij := first g
  have rl := (pairs i j l g).2.2.2.2.2.1
  have hr := close T ij hx hy
  have hs := close T rl hr hz
  have out : act p (i+j+l) l ⁅⁅x,y⁆,z⁆ = ⁅act p (i+j) l ⁅x,y⁆,z⁆ + ⁅⁅x,y⁆,D p l z⁆ := by
    have t := plane p (PencilTwist.flip rl) hz hr
    rw [add_comm l (i+j),symm (k := k) z ⁅x,y⁆,onK p d (PencilTwist.flip rl) hz hz₀,
      symm (k := k) (D p l z),symm (k := k) z,add_comm (⁅⁅x,y⁆,D p l z⁆)] at t
    exact t
  have hr₀ : Q p (i+j) ⁅Q p i x,y⁆ = 0 := by
    rw [derive p d ij (image p hx) hy,kill p d ij.1 hx,hy₀,zero_lie,lie_zero,add_zero]
  unfold delta path a b edges
  rw [shift p d h hs,out,shift p d f hr,plane p ij hx hy,onK p d (PencilTwist.flip ij) hy hy₀,
      shift p d e hx,derive p d rl hr hz,hz₀,lie_zero,add_zero,derive p d ij hx hy,hy₀,lie_zero,
      add_zero,derivK p d rl (close T ij (image p hx) hy) hz hr₀ hz₀,
      derivK p d ij (image p hx) hy (kill p d ij.1 hx) hy₀]
  simp only [add_lie,smul_lie,CharTwo.add_sq,add_smul,smul_add]
  linear_combination (norm := abel) twice (k := k) ⁅⁅act p i j x,y⁆,z⁆ +
    twice (k := k) ⁅⁅x,D p j y⁆,z⁆ + twice (k := k) ⁅⁅x,y⁆,D p l z⁆

theorem six (g : PencilLabels.Free i j l) (hx : x ∈ W i) (hy : y ∈ W j) (hz : z ∈ W l)
    (hy₀ : Q p j y = 0) (hz₀ : Q p l z = 0) :
    path p i j l (Q p i x) y z = path p i l j (Q p i x) z y := by
  rw [← expand p d g hx hy hz hy₀ hz₀,← expand p d (permute _ _ _ g).1 hx hz hy hz₀ hy₀]
  exact symmetric p d g hx hy hz hy₀ hz₀

end LieCharTwo.PencilJacobi
