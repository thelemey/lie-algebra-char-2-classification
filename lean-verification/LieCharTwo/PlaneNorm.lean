import LieCharTwo.Note207
import LieCharTwo.SpinPlane

namespace LieCharTwo.PlaneNorm

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {W : I → Submodule k L} (T : Table W) {i j r : I}

theorem cliff (ij : Pair i j) (e : i+j = r) (ir : Pair i r) (f : i+r = j)
    (a b : W i) (y : W j) :
    PencilTable.mul T ir f a (PencilTable.mul T ij e b y) +
    PencilTable.mul T ir f b (PencilTable.mul T ij e a y) = (family T i).F j a b • y := by
  apply Subtype.ext
  have t := T.square i j ij (a+b) y
  rw [T.polar _ _ ij,Submodule.coe_add,add_lie,add_lie,lie_add,lie_add,
    T.square _ _ ij,T.square _ _ ij,add_smul,add_smul] at t
  change ⁅(a : L),⁅(b : L),(y : L)⁆⁆ + ⁅(b : L),⁅(a : L),(y : L)⁆⁆ = form W T.χ i j a b • (y : L)
  linear_combination (norm := abel) t

omit [CharP k 2] in
theorem zero (ij : Pair i j) (e : i+j = r) (ir : Pair i r) (a : W i) (z : T.q i j a = 0) :
    T.q i r a = 0 := by
  have := T.full r ir.2.1
  obtain ⟨x,nx⟩ := exists_ne (0 : W r)
  have t := T.square _ _ ir a x
  have u := T.square _ _ ij a (PencilTable.mul T ir (by rw [← e,(line ij rfl).2.2.2.2]) a x)
  rw [z,zero_smul] at u
  change ⁅(a : L),⁅(a : L),⁅(a : L),(x : L)⁆⁆⁆ = 0 at u
  rw [t,lie_smul] at u
  rcases smul_eq_zero.mp u with h|h
  · exact h
  rw [h,lie_zero] at t
  exact (smul_eq_zero.mp t.symm).resolve_right (fun e => nx (Subtype.ext e))

/-- Auxiliary fact in §2 of Note 207 with the two arrows realized by brackets. -/
theorem auxiliary [FiniteDimensional k L] (ij : Pair i j) (e : i+j = r) (ir : Pair i r) (f : i+r = j)
    (N : End k (W i)) (D : End k (W j)) (E : End k (W r))
    (nil : N^2 = 0) (ri : finrank k (LinearMap.range N) = 4) (rj : finrank k (LinearMap.range D) = 4)
    (rr : finrank k (LinearMap.range E) = 4) (dj : finrank k (W j) = 8) (dr : finrank k (W r) = 8)
    (u : ∀ a y, E (PencilTable.mul T ij e a y) =
      PencilTable.mul T ij e (N a) y + PencilTable.mul T ij e a (D y))
    (v : ∀ a z, D (PencilTable.mul T ir f a z) =
      PencilTable.mul T ir f (N a) z + PencilTable.mul T ir f a (E z)) :
    ∃ a ∈ LinearMap.range N, T.q i j a ≠ 0 := by
  let p : SpinPlane.Plane N D E ((family T i).F j) :=
    ⟨PencilTable.mul T ij e,PencilTable.mul T ir f,cliff T ij e ir f,
      fun a b z => by rw [← neighbor T e]; exact cliff T ir f ij e a b z,u,v⟩
  by_contra! h
  apply SpinPlane.exclude p (T.nd _ _ ij) ((family T i).sym j) ri dj dr rj rr nil
  · intro a ha y
    apply Subtype.ext
    have t := T.square _ _ ij a y
    rw [h _ ha,zero_smul] at t
    exact t
  · intro a ha z
    apply Subtype.ext
    have t := T.square _ _ ir a z
    rw [zero T ij e ir a (h _ ha),zero_smul] at t
    exact t

variable [FiniteDimensional k L] [IsAlgClosed k] (G : Grading W) (h : Regular G) (p : Base (table G h))

/-- The nonzero square required by Note 208, §4. -/
theorem nonzero (ij : Pair i j) (ranks : ∀ a, a ≠ 0 → finrank k (LinearMap.range (mainOp p a)) = 4) :
    ∃ a ∈ LinearMap.range (mainOp p i), (table G h).q i j a ≠ 0 := by
  have ir := PencilTwist.flip (plus ij)
  have f := (line ij rfl).2.2.2.2
  have good := PencilZero.good G h p
  have nil := PencilSmall.zero p G.dim (PencilGeneric.small p G.dim good) ij.1
  apply auxiliary (table G h) ij rfl ir f _ _ _ nil (ranks i ij.1) (ranks j ij.2.1)
    (ranks _ ir.2.1) (G.dim j ij.2.1) (G.dim _ ir.2.1) (PencilGeneric.mixed p G.dim good ij)
  have rule (a b c) (ab : Pair a b) (e : a+b = c) (x : W a) (y : W b) :
      mainOp p c (PencilTable.mul (table G h) ab e x y) =
        PencilTable.mul (table G h) ab e (mainOp p a x) y + PencilTable.mul (table G h) ab e x (mainOp p b y) := by
    subst c
    exact PencilGeneric.mixed p G.dim good ab x y
  exact rule _ _ _ ir f

end LieCharTwo.PlaneNorm
