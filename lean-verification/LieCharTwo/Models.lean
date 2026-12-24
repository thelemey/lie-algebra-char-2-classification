import LieCharTwo.Frame

namespace LieCharTwo

open Module
universe u

/-- The objects being classified. The field, and not a marked torus, is fixed. -/
structure Model (k : Type u) [Field k] where
  V : Type u
  [ring : LieRing V]
  [alg : LieAlgebra k V]
  [finite : FiniteDimensional k V]
  [simple : LieAlgebra.IsSimple k V]

attribute [instance] Model.ring Model.alg Model.finite Model.simple

namespace Model
variable {k : Type u} [Field k] [CharP k 2]

def Iso (A B : Model k) : Prop := Nonempty (A.V ≃ₗ⁅k⁆ B.V)
noncomputable def dim (A : Model k) : ℕ := finrank k A.V
noncomputable def envDim (A : Model k) : ℕ := finrank k (envelope k A.V)
def rank (A : Model k) (n : ℕ) : Prop := HasRank k A.V n

def ZeroBranch (n : ℕ) (A : Model k) : Prop :=
  A.rank n ∧ ∃ T : Frame k A.V n, T.H = ⊥

omit [CharP k 2] in
/-- Both directions of coverage, plus separation of different indices. -/
def ExactList {ι : Type*} (P : Model k → Prop) (R : ι → Model k) : Prop :=
  (∀ A, P A ↔ ∃ i, A.Iso (R i)) ∧ ∀ i j, (R i).Iso (R j) ↔ i = j

/-- A concrete presentation by the three divided-power Witt generators. -/
def Witt3 (A : Model k) : Prop :=
  ∃ e : Basis (Fin 3) k A.V, ⁅e 0, e 1⁆ = e 0 ∧ ⁅e 0, e 2⁆ = e 1 ∧ ⁅e 1, e 2⁆ = e 2

/-- The restriction to S is surjective, respects brackets and has central kernel exactly Z(S).
The linear map on the ambient matrix space avoids a choice of quotient coordinates. -/
def ModCenter (A : Model k) {ι : Type} [Fintype ι] (S : Set (Matrix ι ι k)) : Prop :=
  ∃ f : Matrix ι ι k →ₗ[k] A.V, (∀ z, ∃ x ∈ S, f x = z) ∧
    (∀ x ∈ S, ∀ y ∈ S, f (x * y - y * x) = ⁅f x, f y⁆) ∧
    ∀ x ∈ S, f x = 0 ↔ ∀ y ∈ S, x * y = y * x

def ProjectiveSL (A : Model k) (m : ℕ) : Prop :=
  A.ModCenter {x : Matrix (Fin m) (Fin m) k | Matrix.trace x = 0}

abbrev SpIndex := Fin 4 × Fin 2
abbrev Mat8 (K : Type*) := Matrix SpIndex SpIndex K

def derivedSet (S : Set (Mat8 k)) : Set (Mat8 k) :=
  ↑(Submodule.span k {z | ∃ x ∈ S, ∃ y ∈ S, z = x * y - y * x})

def Symplectic26 (A : Model k) : Prop :=
  let J : Mat8 k := Matrix.of fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0
  let sp : Set (Mat8 k) := {x | x.transpose * J + J * x = 0}
  A.ModCenter (derivedSet (derivedSet sp))

/-- Notes 19 and 26. The row also fixes the multiplicity at every maximal frame. -/
def Row2 (A : Model k) (d h e : ℕ) : Prop :=
  A.rank 2 ∧ A.dim = h + 3*d ∧ A.envDim = e ∧
    ∀ T : Frame k A.V 2, T.Full d ∧ finrank k T.H = h

def RankTwoList (k : Type u) [Field k] [CharP k 2] : Prop :=
  ∃ A B C D : Model k,
    A.Witt3 ∧ B.ProjectiveSL 3 ∧ C.ProjectiveSL 4 ∧ D.Symplectic26 ∧
    A.Row2 1 0 5 ∧ B.Row2 2 2 8 ∧ C.Row2 4 2 14 ∧ D.Row2 8 2 26 ∧
    ExactList (fun M => M.rank 2) ![A, B, C, D]

abbrev Param16 (K : Type u) [Field K] := {b : K // b ≠ 0 ∧ b ≠ 1} ⊕ Fin 4

def same16 : Param16 k → Param16 k → Prop
  | .inl x, .inl y =>
    let b := x.val
    let c := y.val
    c = b ∨ c = 1+b ∨ c = 1/b ∨ c = 1/(1+b) ∨ c = b/(1+b) ∨ c = (1+b)/b
  | .inr i, .inr j => i = j
  | _, _ => False

end Model
end LieCharTwo
