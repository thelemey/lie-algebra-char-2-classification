import LieCharTwo.SpinNonzero
import LieCharTwo.PencilSwitch

namespace LieCharTwo.SpecialRanks

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {W : I → Submodule k L} (G : Grading W) {i j r : I}

omit [CharP k 2] in
def mul (e : i+j = r) : W i →ₗ[k] W j →ₗ[k] W r :=
  LinearMap.mk₂ k (fun x y => ⟨⁅(x : L),(y : L)⁆,e ▸ G.close _ _ _ x.property _ y.property⟩)
    (by intros; ext; simp [add_lie]) (by intros; ext; simp [smul_lie])
    (by intros; ext; simp [lie_add]) (by intros; ext; simp [lie_smul])

theorem cliff (e : i+j = r) (f : i+r = j) (a b : W i) (x : W j) :
    mul G f a (mul G e b x) + mul G f b (mul G e a x) = form W G.χ i j a b • x := by
  apply Subtype.ext
  change ⁅(a : L),⁅(b : L),(x : L)⁆⁆ + ⁅(b : L),⁅(a : L),(x : L)⁆⁆ = G.χ j ⁅(a : L),(b : L)⁆ • (x : L)
  rw [← G.act _ (PencilSwitch.same G a.property b.property) _ _ x.property,leibniz_lie,add_assoc,
    twice (k := k),add_zero]

omit [CharP k 2] in
theorem along (x y : W i) : form W G.χ i (i+j) x y = form W G.χ i j x y := by
  change G.χ (i+j) ⁅(x : L),(y : L)⁆ = G.χ j _
  rw [G.add _ (PencilSwitch.same G x.property y.property),diag G x.property y.property,zero_add]

variable (N : ∀ a, End k (W a))
  (rule : ∀ {a b c : I} (e : a+b = c) (x : W a) (y : W b),
    N c (mul G e x y) = mul G e (N a x) y + mul G e x (N b y))

include rule in
theorem split [FiniteDimensional k L] (ij : Pair i j) (nd : (form W G.χ i j).Nondegenerate)
    (rk : finrank k (LinearMap.range (N i)) = 4) (nil : (N i)^2 = 0)
    (sq : ∀ a ∈ LinearMap.range (N i), G.sqr a = 0) :
    N j ≠ 0 ∧ N (i+j) ≠ 0 ∧ ¬(finrank k (LinearMap.range (N j)) = 4 ∧
      finrank k (LinearMap.range (N (i+j))) = 4) := by
  have f := (line ij rfl).2.2.2.2
  let p : SpinPlane.Plane (N i) (N j) (N (i+j)) (form W G.χ i j) :=
    ⟨mul G rfl,mul G f,cliff G rfl f,fun a b z => by rw [← along G]; exact cliff G f rfl a b z,
      rule rfl,rule f⟩
  have sym (x y : W i) : form W G.χ i j x y = form W G.χ i j y x := by
    change G.χ j ⁅(x : L),(y : L)⁆ = G.χ j ⁅(y : L),(x : L)⁆
    rw [← lie_skew,map_neg,PencilTable.minus]
  have dj := G.dim j ij.2.1
  have dr := G.dim _ (plus ij).1
  let : Nontrivial (W j) := finrank_pos_iff.mp (by omega : 0 < finrank k (W j))
  let : Nontrivial (W (i+j)) := finrank_pos_iff.mp (by omega : 0 < finrank k (W (i+j)))
  refine ⟨SpinNonzero.nonzero p nd sym rk nil,SpinNonzero.nonzero (SpinPlane.opposite p) nd sym rk nil,?_⟩
  rintro ⟨rj,rr⟩
  apply SpinPlane.exclude p nd sym rk dj dr rj rr nil
  · intro a ha y
    apply Subtype.ext
    change ⁅(a : L),⁅(a : L),(y : L)⁆⁆ = 0
    rw [← G.restricted,sq a ha,zero_lie]
  intro a ha z
  apply Subtype.ext
  change ⁅(a : L),⁅(a : L),(z : L)⁆⁆ = 0
  rw [← G.restricted,sq a ha,zero_lie]

end LieCharTwo.SpecialRanks
