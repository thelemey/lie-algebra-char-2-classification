import LieCharTwo.Envelope

namespace LieCharTwo

open Module

abbrev Index (n : ℕ) := Fin n → ZMod 2

/-- Ordered toral basis in the minimal 2-envelope, not necessarily of maximal dimension. -/
structure Frame (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] (n : ℕ) where
  op : Fin n → LieDerivation k L L
  inside : ∀ i, op i ∈ envelope k L
  independent : LinearIndependent k op
  commute : ∀ i j x, op i (op j x) = op j (op i x)
  idem : ∀ i x, op i (op i x) = op i x

/-- Absolute rank in terms of frames, including the upper bound. -/
def HasRank (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] (n : ℕ) : Prop :=
  Nonempty (Frame k L n) ∧ ∀ m, Nonempty (Frame k L m) → m ≤ n

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

def scalar (K : Type*) [Field K] [CharP K 2] : ZMod 2 →+* K :=
  ZMod.castHom (dvd_refl 2) K

namespace Frame

variable (T : Frame k L n)

def X (a : Index n) : Submodule k L := weight T.op (fun i => scalar k (a i))

def H : Submodule k L := T.X 0

def C : Set (LieDerivation k L L) := {D | D ∈ envelope k L ∧ ∀ i, ⁅T.op i, D⁆ = 0}

noncomputable def mult (a : Index n) : ℕ := finrank k (T.X a)

def Full (d : ℕ) : Prop := 0 < d ∧ ∀ a : Index n, a ≠ 0 → T.mult a = d

def Uniform : Prop := ∀ a b : Index n, a ≠ 0 → b ≠ 0 → T.X a ≠ ⊥ → T.X b ≠ ⊥ →
  T.mult a = T.mult b

end Frame

end LieCharTwo
