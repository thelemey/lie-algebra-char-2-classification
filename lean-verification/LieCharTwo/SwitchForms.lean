import LieCharTwo.SwitchFrame
import LieCharTwo.PlaneDouble

namespace LieCharTwo.SwitchForms

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {i a : Index n} (p : Data T) (u : SwitchAxis.Axis T i) {x y : L}

open SwitchAxis

def pair (a : Index n) (x y : L) := (1+u.c a)^2 • ⁅x,y⁆ + ⁅⁅u.v,x⁆,⁅u.v,y⁆⁆

theorem mem (m : x ∈ T.X a) (l : y ∈ T.X a) : pair u a x y ∈ T.H :=
  T.H.add_mem (T.H.smul_mem _ (T.same_mem_H m l))
    (T.same_mem_H (T.bracket_mem u.wt m) (T.bracket_mem u.wt l))

theorem bracket (m : x ∈ T.X a) (l : y ∈ T.X a) :
    ⁅F u x,F u y⁆ = F u (pair u a x y) := by
  have g : (1+u.c a)^2 + (u.c a^2+u.c a) = 1+u.c a := by
    rw [CharTwo.add_sq,one_pow,add_assoc,← add_assoc (u.c a ^ 2),PencilElimination.twice (k := k),zero_add]
  have z : u.c 0 = 0 := SwitchDiagonal.zero u.c u.add
  rw [value u (a := 0) (mem u m l),z,add_zero,one_smul,value u m,value u l,pair]
  simp only [add_lie,lie_add,smul_lie,lie_smul,leibniz_lie u.v x y,
    leibniz_lie u.v ⁅u.v,x⁆ ⁅u.v,y⁆,u.sq _ _ m,u.sq _ _ l]
  linear_combination (norm := module) -g • ⁅⁅u.v,x⁆,y⁆ - g • ⁅x,⁅u.v,y⁆⁆

variable (b : Index n)

def extra (v : L) (a : Index n) : LinearMap.BilinForm k (T.X a) :=
  LinearMap.mk₂ k (fun x y : T.X a => p.χ b ⁅⁅v,(x : L)⁆,⁅v,(y : L)⁆⁆)
    (by intros; simp [add_lie,lie_add]) (by intros; simp [smul_lie,lie_smul])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])

def linear (a : Index n) (v : L) (s d : k) :=
  (1+d)^2 • PlaneDouble.form (T.X a) (p.χ b) + s^2 • extra p b v a

def table (a i : Index n) (v : L) (s d r : k) :=
  linear p b a v s d + r • linear p i a v s d

theorem eval (a i : Index n) (v : L) (s d r : k) (x y : T.X a) :
    table p b a i v s d r x y =
      let z := (1+d)^2 • ⁅(x : L),(y : L)⁆ + ⁅⁅s • v,(x : L)⁆,⁅s • v,(y : L)⁆⁆
      p.χ b z + r * p.χ i z := by
  simp only [table,linear,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,smul_lie,lie_smul,
    smul_smul,← sq,map_add,map_smul] <;> rfl

variable [FiniteDimensional k L]

theorem regular (a : Index n) (v : L) (s : k) (eq : u.v = s • v)
    (h : Function.Injective (table p b a i v s (u.c a) (u.c b))) :
    CubicCriterion.RegularPair ((SwitchFrame.frame u).X a) ((SwitchFrame.frame u).X b) := by
  rw [SwitchFrame.weight,SwitchFrame.weight]
  rintro _ ⟨x,m,rfl⟩ nx
  have g : ∃ y : T.X a, table p b a i v s (u.c a) (u.c b) ⟨x,m⟩ y ≠ 0 := by
    by_contra! e
    have z : (⟨x,m⟩ : T.X a) = 0 := h (by ext y; rw [map_zero,LinearMap.zero_apply]; exact e y)
    exact nx (by rw [show x = 0 from congrArg Subtype.val z,map_zero])
  obtain ⟨y,l⟩ := g
  refine ⟨_,⟨y,y.property,rfl⟩,_,l,?_⟩
  rintro _ ⟨w,t,rfl⟩
  rw [bracket u m y.property,tor p u t (mem u m y.property),eval,← eq] <;> rfl

end LieCharTwo.SwitchForms
