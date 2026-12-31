import LieCharTwo.FlagPairs
import LieCharTwo.IsotropicFlag

namespace LieCharTwo.SpinScalar

open Module LinearMap

variable {k X V : Type*} [Field k] [CharP k 2] [AddCommGroup X] [Module k X]
  [AddCommGroup V] [Module k V] [FiniteDimensional k X] [FiniteDimensional k V]
  (B : LinearMap.BilinForm k X) (P : X →ₗ[k] End k V)

def TrivialComm : Prop :=
  ∀ C : End k V, (∀ x, C (C x) = 0) → (∀ a x, C (P a x) = P a (C x)) → ∀ x, C x = 0

/-- Note 22's divisibility argument applies even without a quadratic refinement. -/
theorem minimal (m : ℕ) [IsAlgClosed k] (alt : B.IsAlt) (nd : B.Nondegenerate)
    (dx : finrank k X = 2*m) (dv : finrank k V = 2^m)
    (weyl : ∀ a b x, P a (P b x) = P b (P a x) + B a b • x) : ∀ M : Submodule k V, (∀ a, ∀ x ∈ M, P a x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  have t : StrictFamily (fun _ : Unit => (0 : End k X)) :=
    ⟨fun n => if n = 0 then ⊥ else ⊤,by simp,⟨1,by simp⟩,fun _ _ _ _ => by simp⟩
  obtain ⟨U,e,f,_,iso,_,mem,pair⟩ := t.flag alt nd (by intros; simp) m (by omega)
  have h : FlagPairs (fun i => P (e i)) (fun j => P (f j)) := by
    intro i j ij x
    have g : B (e i) (e j) = 0 := iso (mem j) _ (mem i)
    constructor
    · simpa only [g,zero_smul,add_zero] using weyl (e i) (e j) x
    · simpa only [(pair i j ij).1,ite_smul,one_smul,zero_smul] using weyl (e i) (f j) x
  intro M r
  exact h.irreducible dv M (fun i => r (e i)) (fun j => r (f j))

theorem irreducible [IsAlgClosed k] (alt : B.IsAlt) (nd : B.Nondegenerate)
    (dx : finrank k X = 8) (dv : finrank k V = 16)
    (weyl : ∀ a b x, P a (P b x) = P b (P a x) + B a b • x) : ∀ M : Submodule k V, (∀ a, ∀ x ∈ M, P a x ∈ M) → M = ⊥ ∨ M = ⊤ :=
  minimal B P 4 alt nd dx dv weyl

theorem trivial_of_minimal (m : ℕ) [IsAlgClosed k] (alt : B.IsAlt) (nd : B.Nondegenerate)
    (dx : finrank k X = 2*m) (dv : finrank k V = 2^m)
    (weyl : ∀ a b x, P a (P b x) = P b (P a x) + B a b • x) : TrivialComm P := by
  intro C sq comm
  have stable (a : X) (x : V) (hx : x ∈ ker C) : P a x ∈ ker C := by
    rw [mem_ker,comm,mem_ker.mp hx,map_zero]
  rcases minimal B P m alt nd dx dv weyl (ker C) stable with u|u
  · intro x
    have a : C x ∈ ker C := mem_ker.mpr (sq x)
    rwa [u,Submodule.mem_bot] at a
  intro x
  apply mem_ker.mp
  rw [u]
  trivial

theorem rigidity [IsAlgClosed k] (alt : B.IsAlt) (nd : B.Nondegenerate)
    (dx : finrank k X = 8) (dv : finrank k V = 16)
    (weyl : ∀ a b x, P a (P b x) = P b (P a x) + B a b • x) : TrivialComm P := 
  trivial_of_minimal B P 4 alt nd dx dv weyl

end LieCharTwo.SpinScalar
