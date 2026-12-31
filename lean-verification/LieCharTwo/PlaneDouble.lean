import LieCharTwo.SectionWeights
import LieCharTwo.SpinScalar
import LieCharTwo.ProportionalForms

namespace LieCharTwo.PlaneDouble

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} (p : Data T) {i j : Index n}
  (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)

def V (T : Frame k L n) (i j : Index n) := T.X j ⊔ T.X (i+j)

theorem shift {x y : L} (m : x ∈ T.X i) (l : y ∈ V T i j) : ⁅x,y⁆ ∈ V T i j := by
  obtain ⟨u,r,v,t,rfl⟩ := Submodule.mem_sup.mp l
  have g := T.bracket_mem m t
  rw [back] at g
  rw [lie_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (T.bracket_mem m r)) (Submodule.mem_sup_left g)

def action (T : Frame k L n) (i j : Index n) : T.X i →ₗ[k] End k (V T i j) :=
  LinearMap.mk₂ k (fun (x : T.X i) (y : V T i j) =>
    (⟨⁅(x : L),(y : L)⁆,shift x.property y.property⟩ : V T i j))
    (by intros; apply Subtype.ext; simp [add_lie])
    (by intros; apply Subtype.ext; simp [smul_lie])
    (by intros; apply Subtype.ext; simp [lie_add])
    (by intros; apply Subtype.ext; simp [lie_smul])

def form (M : Submodule k L) (g : L →ₗ[k] k) : LinearMap.BilinForm k M :=
  LinearMap.mk₂ k (fun x y : M => g ⁅(x : L),(y : L)⁆)
    (by intros; simp [add_lie]) (by intros; simp [smul_lie])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])

theorem alternate (M : Submodule k L) (g : L →ₗ[k] k) : (form M g).IsAlt := by
  intro x; change g ⁅(x : L),(x : L)⁆ = 0; rw [lie_self,map_zero]

theorem regular (M : Submodule k L) (g : L →ₗ[k] k)
    (r : ∀ x ∈ M, (∀ y ∈ M, g ⁅x,y⁆ = 0) → x = 0) : (form M g).Nondegenerate := by
  constructor
  · intro x h
    exact Subtype.ext (r x x.property (fun y m => h ⟨y,m⟩))
  intro x h
  apply Subtype.ext
  apply r _ x.property
  intro y m
  rw [← lie_skew,map_neg,neg_eq_zero]
  exact h ⟨y,m⟩

include a b c in
theorem nd : (form (T.X i) (p.χ j)).Nondegenerate := by
  apply regular
  intro x m g; by_contra v
  obtain ⟨y,l,u⟩ := witness p ⟨a,b,c⟩ m v
  exact u (g y l)

include p a b c in
theorem irreducible [FiniteDimensional k L] [IsAlgClosed k] :
    ProportionalForms.Irreducible (action T i j) := by
  have h : j ≠ i+j := fun u => a (add_right_cancel (u.symm.trans (zero_add j).symm))
  have d : Disjoint (T.X j) (T.X (i+j)) := by
    obtain ⟨P,idP,kill⟩ := T.selector j
    exact Submodule.disjoint_def.mpr fun x m l => (idP x m).symm.trans (kill _ h.symm x l)
  have size := Submodule.finrank_sup_add_finrank_inf_eq (T.X j) (T.X (i+j))
  rw [d.eq_bot,finrank_bot,add_zero] at size
  have g (v : Index n) (q : v ≠ 0) : finrank k (T.X v) = 8 := p.full.2 v q
  rw [g j b,g _ (SectionWeights.nz c)] at size
  refine SpinScalar.irreducible (form (T.X i) (p.χ j)) (action T i j) (alternate _ _)
    (nd p a b c) (g i a) size ?_
  intro x y w
  apply Subtype.ext
  change ⁅(x : L),⁅(y : L),(w : L)⁆⁆ = ⁅(y : L),⁅(x : L),(w : L)⁆⁆ +
    p.χ j ⁅(x : L),(y : L)⁆ • (w : L)
  rw [leibniz_lie,add_comm]
  congr 1
  obtain ⟨u,r,v,t,e⟩ := Submodule.mem_sup.mp w.property
  have z := T.same_mem_H x.property y.property
  rw [← e,lie_add,p.act _ z j _ r,p.act _ z _ _ t,p.sum,diagonal p x.property y.property,zero_add,smul_add]

end LieCharTwo.PlaneDouble
