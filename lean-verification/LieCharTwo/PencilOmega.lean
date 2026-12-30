import LieCharTwo.PencilRange

namespace LieCharTwo.PencilOmega

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilEdges PencilRange PencilImage

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l r : I}

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

theorem self (ij : Pair i j) (x y : W i) :
    (family T i).F j (M p i x) y = (family T i).F j x (M p i y) := by
  obtain ⟨l,g⟩ := basis i j ij
  rw [← (powers p d ij).1,axis_eq p g,part_eq p ij,sq,mul_apply_eq_comp,mul_apply_eq_comp]
  have t := (PencilPart.paired T g (p.β i l / p.β i j) (p.β i j ^ 2)).adj
  rw [t,t]

theorem exists_pairing (ij : Pair i j) :
    ∃ B, Induced (canonical (M p i)) ((family T i).F j) B :=
  exists_form _ _ (self p d ij)

noncomputable def omega (d : ∀ a, a ≠ 0 → finrank k (W a) = 8) (ij : Pair i j) :=
  (exists_pairing p d ij).choose

theorem eval (ij : Pair i j) (x : W i) (y : R p i) :
    omega p d ij (proj p i x) y = (family T i).F j x y.val := by
  obtain ⟨v,rfl⟩ := onto p y
  exact (exists_pairing p d ij).choose_spec x v

theorem nd (ij : Pair i j) : (omega p d ij).Nondegenerate :=
  PencilImage.nondegenerate (exists_pairing p d ij).choose_spec (T.nd _ _ ij) (self p d ij)

theorem rest (ij : Pair i j) (x : W i) : der p i (proj p i x) = proj p i (axis p i j x) := by
  apply Subtype.ext
  change mainOp p i (M p i x) = M p i (axis p i j x)
  rw [← agree p d ij (M p i x) (kernel p d ij.1 (proj p i x)),← (powers p d ij).1]
  rfl

theorem adj (ij : Pair i j) (x y : R p i) :
    omega p d ij (der p i x) y = omega p d ij x (der p i y) := by
  obtain ⟨v,rfl⟩ := onto p x
  obtain ⟨l,g⟩ := basis i j ij
  rw [rest p d ij,eval,eval,show (der p i y).val = axis p i j y.val from
    (agree p d ij _ (kernel p d ij.1 y)).symm,axis_eq p g,part_eq p ij]
  exact (PencilPart.paired T g _ _).adj _ _

theorem change (g : PencilLabels.Free i j l) (x y : R p i) :
    (p.β i j / p.β i l) * omega p d (first (permute _ _ _ g).1) x y =
      omega p d (first g) (x + u p i j l • der p i x) y := by
  obtain ⟨v,rfl⟩ := onto p x
  have ha := p.nz _ _ (first g)
  have hb := p.nz _ _ (first (permute _ _ _ g).1)
  rw [rest p d (first g),map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    eval,eval,eval,axis_eq p g,PencilNormal.read p (first g),smul_eq_mul,u]
  field_simp
  have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  ring_nf
  simp [ch]

theorem dual (ij : Pair i j) (e : i+j = r) (rj : Pair r j) (f : r+j = i)
    (y : R p j) (x : R p i) (v : R p r) :
    omega p d rj (arrow p d ij e y x) v = omega p d ij x (arrow p d rj f y v) := by
  obtain ⟨w,rfl⟩ := onto p x
  have t : arrow p d ij e y (proj p i w) = proj p r (PencilTable.mul T ij e w y.val) :=
    Subtype.ext (intertwine p d ij e y w)
  obtain ⟨jr,ri,h,o,_⟩ := line ij e
  rw [t,eval,eval,jacobi T ij jr ri e h o j]
  have z : (family T j).F j y.val (PencilTable.mul T ri o v.val w) = 0 := T.diag _ _ _
  have a : PencilTable.mul T jr h y.val v.val = (arrow p d rj f y v).val :=
    Subtype.ext (PencilJacobi.symm (k := k) _ _)
  rw [z,add_zero,a]

theorem isotropic (ij : Pair i j) (x y : R p i) : (family T i).F j x.val y.val = 0 := by
  obtain ⟨w,rfl⟩ := onto p x
  change (family T i).F j (M p i w) y.val = 0
  rw [self p d ij,kernel p d ij.1,map_zero]

theorem comm (ij : Pair i j) (e : i+j = r) (rj : Pair r j) (f : r+j = i)
    (y z : R p j) (x : R p i) :
    arrow p d rj f z (arrow p d ij e y x) = arrow p d rj f y (arrow p d ij e z x) := by
  have t := back p d ij e rj f (y+z) x
  rw [Submodule.coe_add,T.polar _ _ (PencilTwist.flip ij),show form W T.χ j i y.val z.val = 0 from
    isotropic p d (PencilTwist.flip ij) y z,add_zero,add_smul] at t
  simp only [map_add,LinearMap.add_apply,back p d ij e rj f] at t
  linear_combination (norm := abel) t - PencilElimination.twice (k := k) (arrow p d rj f y (arrow p d ij e z x))

open PencilEvaluations

theorem norm [Nontrivial (R p i)] (ij : Pair i j) (e : i+j = r) (rj : Pair r j) (f : r+j = i)
    (y : R p j) (ny : T.q j i y.val ≠ 0) : T.q j r y.val = T.q j i y.val := by
  obtain ⟨x,hx⟩ := exists_ne (0 : R p i)
  have t := inject p d ij e y ny
  have n : arrow p d ij e y x ≠ 0 := fun h => hx (t (h.trans (map_zero _).symm))
  apply smul_left_injective k n
  change T.q j r y.val • arrow p d ij e y x = T.q j i y.val • arrow p d ij e y x
  rw [← back p d rj f ij e,back p d ij e rj f,map_smul]

theorem edge [Nontrivial (R p i)] (ij : Pair i j) (y : R p j)
    (ny : T.q j i (der p j y).val ≠ 0) (c : k) :
    Nonempty (Edge (der p i) (arrow p d ij rfl y) (arrow p d ij rfl (der p j y)) (c • omega p d ij)) := by
  obtain ⟨jr,_,h,_⟩ := line ij rfl
  have rj := PencilTwist.flip jr
  have f := (add_comm _ _).trans h
  refine ⟨⟨arrow p d rj f (der p j y),arrow p d rj f y,der p (i+j),c • omega p d rj,_,ny,
    back p d ij rfl rj f _,?_,PencilRange.rule p d ij y,?_,comm p d ij rfl rj f y _,?_,?_⟩⟩
  · intro x
    rw [back p d rj f ij rfl,norm p d ij rfl rj f _ ny]
  · intro x
    rw [PencilRange.rule p d ij,sqD p d ij.2.1,map_zero,LinearMap.zero_apply,add_zero]
  · intro x v
    simp only [LinearMap.smul_apply,dual p d ij rfl rj f]
  · intro v x
    simp only [LinearMap.smul_apply,dual p d rj f ij rfl]

theorem obstruction [Nontrivial (R p i)] (g : PencilLabels.Free i j l) (y : R p j) (z : R p l)
    (ny : T.q j i (der p j y).val ≠ 0) (nz : T.q l i (der p l z).val ≠ 0)
    (nz₂ : T.q l (i+j) (der p l z).val ≠ 0) : False := by
  have ij := first g
  have h := (permute _ _ _ g).1
  have il := first h
  have m : u p i j l ≠ 0 := inv_ne_zero (mul_ne_zero (p.nz _ _ ij) (p.nz _ _ il))
  obtain ⟨r⟩ := edge p d ij y ny 1
  rw [one_smul] at r
  obtain ⟨s⟩ := edge p d il z nz (p.β i j / p.β i l)
  exact impossible (paths p d g) (identity p d g) (coeff p g) (coeff p h)
    (sqD p d ij.1) y z (sqD p d ij.2.1 y) (sqD p d il.2.1 z)
    (inject p d (pairs i j l g).2.2.2.2.2.1 rfl _ nz₂) m (omega p d ij) _
    (PencilImage.nonzero (nd p d ij)) (adj p d ij) (change p d g) r s

end LieCharTwo.PencilOmega
