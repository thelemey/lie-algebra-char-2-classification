import LieCharTwo.SpecialPencil
import LieCharTwo.SpecialBinary

namespace LieCharTwo.SpecialSection

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} {i j l : I}

omit [CharP k 2] [FiniteDimensional k L] in
theorem other (nd : (form W G.χ (i+j) i).Nondegenerate) : (form W G.χ (j+i) j).Nondegenerate := by
  rw [add_comm j i]
  have t : form W G.χ (i+j) j = form W G.χ (i+j) i := by
    ext x y
    have e := SpecialRanks.along G (j := i) x y
    rwa [add_right_comm,PencilSwitch.cancel,zero_add] at e
  rwa [t]

omit [CharP k 2] [FiniteDimensional k L] in
theorem conjugate {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (N : End k X) (D : End k Y) (e : X ≃ₗ[k] Y) (h : ∀ x, D (e x) = e (N x)) :
    finrank k (LinearMap.range D) = finrank k (LinearMap.range N) := by
  have t : LinearMap.range D = (LinearMap.range N).map e.toLinearMap := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective z
      exact ⟨_,LinearMap.mem_range_self N x,(h x).symm⟩
    rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x,h x⟩
  rw [t]
  exact (e.submoduleMap (LinearMap.range N)).finrank_eq.symm

open PencilLocal PencilNormal PencilCoordinates PencilPropagation SpecialShift SpecialGrading SpecialPencil

variable [IsAlgClosed k] (h : Regular G) (p : Base (table G h)) (s : DirectSum.IsInternal W)
  (v : W i) (res : Note208.Result G h p) (hi : i ≠ 0) (b : Coeff G v)
  (kill : SpecialDerivation.Killed h p v)

local notation "A" => SpecialPencil.op h p s v res hi b
local notation "S" => SpecialGrading.move b s
local notation "R" => (fun j => finrank k (LinearMap.range (SpecialPencil.op h p s v res hi b j)))
local notation "δ₀" => label h p v b

theorem intertwine (x : W i) : A i (SpecialGrading.iso b s i x) = SpecialGrading.iso b s i (mainOp p i x) :=
  Subtype.ext (SpecialDerivation.center h p s v res hi b x)

include kill in
theorem central (g : PencilLabels.Free i j l) :
    finrank k (LinearMap.range (A i)) = 4 ∧ ∀ x ∈ LinearMap.range (A i), (SpecialGrading.move b s).sqr x = 0 := by
  obtain ⟨rk,eq,_⟩ := res _ _ _ g
  refine ⟨(conjugate _ _ (SpecialGrading.iso b s i) (intertwine h p s v res hi b)).trans rk,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := (SpecialGrading.iso b s i).surjective x
  rw [intertwine,SpecialGrading.image,SpecialShift.value,SpecialShift.a,b.fixed,add_zero,one_smul]
  change G.sqr ((mainOp p i x : L) + ⁅(v : L),(mainOp p i x : L)⁆) = 0
  apply kill
  apply LinearMap.mem_ker.mp
  rw [← eq]
  exact LinearMap.mem_range_self _ _

include kill in
theorem split (g : PencilLabels.Free i j l) :
    A j ≠ 0 ∧ A (i+j) ≠ 0 ∧ ¬ (R j = 4 ∧ R (i+j) = 4) := by
  obtain ⟨rk,sq⟩ := central h p s v res hi b kill g
  refine SpecialRanks.split S A ?_ (first g) (SpecialGrading.regular b s h (first g)).1 rk ?_ sq
  · intro a t c e x y
    exact Subtype.ext (SpecialDerivation.leibniz h p s v x y)
  apply LinearMap.ext
  intro x
  exact SpecialPencil.nil h p s v res hi b kill x

include kill in
theorem test (g : PencilLabels.Free i j l) (nz : A j ≠ 0) (x : SpecialGrading.spaces b s j) (hx : A j x = 0) :
    (SpecialGrading.move b s).χ l ((SpecialGrading.move b s).sqr x) = (δ₀ j l)^2 * (SpecialGrading.move b s).χ i ((SpecialGrading.move b s).sqr x) := by
  have nd := SpecialGrading.regular b s h (first g)
  have nr := (SpecialGrading.regular b s h (PencilTwist.flip (plus (first g)))).2
  exact CentralLocal.all S (permute _ _ _ g).2.1 (SpecialGrading.internal b s) nd.2 nd.1
    (SpecialSection.other (G := S) (i := i) (j := j) nr) (A j) (SpecialPencil.nil h p s v res hi b kill) (SpecialPencil.adj h p s v res hi b)
    _ _ (inv_ne_zero (pow_ne_zero _ (p.nz _ _ (first g)))) (SpecialPencil.pencil h p s v res hi b g) nz x hx

include kill in
theorem one (g : PencilLabels.Free i j l) (nz : A j ≠ 0) :
    (R j = 2 ∨ R j = 4) ∧ (R j = 2 → δ₀ j l = 0 ∨ δ₀ j l = 1) := by
  have nd := (SpecialGrading.regular b s h (first g)).2
  have eq := SpecialPencil.pencil h p s v res hi b g
  exact ⟨SpecialBinary.ranks S nd (A j) (SpecialPencil.nil h p s v res hi b kill)
    (SpecialPencil.adj h p s v res hi b) _ _ (inv_ne_zero (pow_ne_zero _ (p.nz _ _ (first g))))
    eq (first g).2.1 nz, SpecialBinary.binary S nd (A j) _ _ eq
      (test h p s v res hi b kill g nz) (first g).2.1⟩

include kill in
/-- Note 209 §3. In each pair the binary neighbor has rank two. -/
theorem ranks (g : PencilLabels.Free i j l) :
    (R j = 2 ∧ R (i+j) = 4 ∧ (δ₀ j l = 0 ∨ δ₀ j l = 1) ∧ δ₀ (i+j) l ≠ 0 ∧ δ₀ (i+j) l ≠ 1) ∨
    (R (i+j) = 2 ∧ R j = 4 ∧ (δ₀ (i+j) l = 0 ∨ δ₀ (i+j) l = 1) ∧ δ₀ j l ≠ 0 ∧ δ₀ j l ≠ 1) := by
  obtain ⟨a,t,u⟩ := split h p s v res hi b kill g
  obtain ⟨x,y⟩ := one h p s v res hi b kill g a
  obtain ⟨z,w⟩ := one h p s v res hi b kill (permute _ _ _ (permute _ _ _ g).2.2).2.1 t
  obtain ⟨na,nb,_,ab,_⟩ := PencilEdges.nonzero p g
  have n1 : p.β i l / p.β i j ≠ 1 := by
    intro e
    exact ab (by rw [(div_eq_one_iff_eq na).mp e,twice (k := k)])
  exact SpecialBinary.result (SpecialPencil.sum h p v b j l) (div_ne_zero nb na) n1 _ _ x z u y w

end LieCharTwo.SpecialSection
