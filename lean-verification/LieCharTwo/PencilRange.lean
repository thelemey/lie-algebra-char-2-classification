import LieCharTwo.PencilSmall
import LieCharTwo.PencilImage
import LieCharTwo.PencilEvaluations

namespace LieCharTwo.PencilRange

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilEdges PencilJacobi PencilImage

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l r : I}

noncomputable abbrev R (i : I) := LinearMap.range (M p i)

noncomputable def proj (i : I) := (M p i).rangeRestrict

theorem onto (x : R p i) : ∃ v, proj p i v = x := (canonical (M p i)).onto x

noncomputable def der (i : I) : End k (R p i) :=
  (mainOp p i).restrict (p := R p i) (by
    rintro _ ⟨v,rfl⟩
    exact ⟨mainOp p i v,rfl⟩)

theorem der_proj (x : W i) : der p i (proj p i x) = proj p i (mainOp p i x) := rfl

theorem valD (x : R p i) : ((der p i x).val : L) = D p i x.val := (D_val p x.val).symm

theorem valM (x : W i) : ((proj p i x).val : L) = Q p i x.val := (Q_val p x).symm

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

theorem kernel (hi : i ≠ 0) (x : R p i) : M p i x.val = 0 := by
  obtain ⟨v,rfl⟩ := onto p x
  exact DFunLike.congr_fun (vanish p d hi) v

theorem kerQ (hi : i ≠ 0) (x : R p i) : Q p i x.val = 0 := by
  rw [Q_val,kernel p d hi,Submodule.coe_zero]

theorem sqD (hi : i ≠ 0) (x : R p i) : der p i (der p i x) = 0 := Subtype.ext (kernel p d hi x)

theorem intertwine (ij : Pair i j) (e : i+j = r) (y : R p j) (x : W i) :
    PencilTable.mul T ij e (M p i x) y.val = M p r (PencilTable.mul T ij e x y.val) := by
  subst r
  apply Subtype.ext
  have t := derive p d ij x.property y.val.property
  rw [kerQ p d ij.2.1,lie_zero,add_zero,Q_val] at t
  exact t.symm.trans (Q_val p (PencilTable.mul T ij rfl x y.val))

noncomputable def arrow (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
    (ij : Pair i j) (e : i+j = r) : R p j →ₗ[k] R p i →ₗ[k] R p r :=
  LinearMap.mk₂ k (fun y x => (⟨PencilTable.mul T ij e x.val y.val,by
    obtain ⟨v,hv⟩ := onto p x
    exact ⟨PencilTable.mul T ij e v y.val,by rw [← hv]; exact (intertwine p d ij e y v).symm⟩⟩ : R p r))
    (by intros; apply Subtype.ext; simp) (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp) (by intros; apply Subtype.ext; simp)

theorem valA (ij : Pair i j) (e : i+j = r) (y : R p j) (x : R p i) :
    ((arrow p d ij e y x).val : L) = ⁅(x.val : L),(y.val : L)⁆ := rfl

theorem rule (ij : Pair i j) (y : R p j) (x : R p i) :
    der p (i+j) (arrow p d ij rfl y x) = arrow p d ij rfl y (der p i x) +
      arrow p d ij rfl (der p j y) x := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [Submodule.coe_add,valA,valD]
  exact derivK p d ij x.val.property y.val.property (kerQ p d ij.1 x) (kerQ p d ij.2.1 y)

theorem back (ij : Pair i j) (e : i+j = r) (rj : Pair r j) (f : r+j = i) (y : R p j) (x : R p i) :
    arrow p d rj f y (arrow p d ij e y x) = T.q j i y.val • x := by
  apply Subtype.ext
  apply Subtype.ext
  exact PencilSmall.square T (PencilTwist.flip ij) y.val x.val.property

theorem inject (ij : Pair i j) (e : i+j = r) (y : R p j) (ny : T.q j i y.val ≠ 0) :
    Function.Injective (arrow p d ij e y) := by
  obtain ⟨jr,_,h,_⟩ := line ij e
  have t := back p d ij e (PencilTwist.flip jr) ((add_comm _ _).trans h) y
  intro x v hx
  apply smul_right_injective (R p i) ny
  change T.q j i y.val • x = T.q j i y.val • v
  rw [← t,← t,hx]

open PencilEvaluations

noncomputable def paths (d : ∀ a, a ≠ 0 → finrank k (W a) = 8) (g : PencilLabels.Free i j l) :
    Paths k (R p i) (R p j) (R p l) (R p (i+j)) (R p (i+l)) (R p (i+j+l)) where
  Y := arrow p d (first g) rfl
  Z := arrow p d (first (permute _ _ _ g).1) rfl
  Y₂ := arrow p d (PencilTwist.flip (pairs i j l g).2.2.2.2.1) (add_right_comm _ _ _)
  Z₂ := arrow p d (pairs i j l g).2.2.2.2.2.1 rfl
  D := der p i
  dy := der p j
  dz := der p l

theorem identity (g : PencilLabels.Free i j l) : Identity (paths p d g)
    (edges p i j l) (edges p i l j) (a p i j l) (b p i j l) (a p i l j) (b p i l j) := by
  intro y z x
  obtain ⟨v,rfl⟩ := onto p x
  apply Subtype.ext
  apply Subtype.ext
  simp only [paths,PencilElimination.H,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    Submodule.coe_add,Submodule.coe_smul_of_tower,valA,valD,valM]
  exact six p d g v.property y.val.property z.val.property
    (kerQ p d (first g).2.1 y) (kerQ p d (first (permute _ _ _ g).1).2.1 z)

omit d [IsAlgClosed k] in
theorem coeff (g : PencilLabels.Free i j l) : edges p i j l ≠ 0 := by
  obtain ⟨na,_,nc,ab,_,bc,_⟩ := nonzero p g
  rw [evaluate,PencilCoefficients.sum na ab bc,PencilObstruction.alpha]
  exact div_ne_zero nc (by repeat' first | assumption | apply mul_ne_zero)

end LieCharTwo.PencilRange
