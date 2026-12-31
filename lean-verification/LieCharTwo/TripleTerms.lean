import LieCharTwo.TripleParity

namespace LieCharTwo.TripleTerms

open TripleParity

abbrev Letter := Fin 8
abbrev Var := Fin 10
abbrev Linear := Letter × Var
abbrev Quad := Letter × Var × Var

def lin (p : Linear) : ℕ := p.1.val + 8*p.2.val
def quad (p : Quad) : ℕ :=
  p.1.val + 8*(min p.2.1.val p.2.2.val + 10*max p.2.1.val p.2.2.val)

def out (n : ℕ) := Fin.ofNat 8 n
def left (n : ℕ) := Fin.ofNat 10 (n / 8)
def right (n : ℕ) := Fin.ofNat 10 (n / 80)

theorem low : ∀ i : Linear, lin i < 80 ∧ out (lin i) = i.1 ∧ left (lin i) = i.2 := by decide +kernel

theorem high : ∀ i : Quad, quad i < 800 ∧ out (quad i) = i.1 ∧
    ((left (quad i),right (quad i)) = i.2 ∨ (left (quad i),right (quad i)) = i.2.swap) := by
  decide +kernel

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  (x : Var → k) (v : Letter → V)

def one (p : Linear) := x p.2 • v p.1
def two (p : Quad) := (x p.2.1 * x p.2.2) • v p.1

theorem single (ps : List Linear) (h : mask lin ps = 0) : (ps.map (one x v)).sum = 0 := by
  refine cancel (k := k) lin 80 (fun i => (low i).1) (fun n => x (left n) • v (out n)) _
    (fun i => ?_) ps h
  change x (left (lin i)) • v (out (lin i)) = _
  rw [(low i).2.1,(low i).2.2] <;> rfl

theorem product (ps : List Quad) (h : mask quad ps = 0) : (ps.map (two x v)).sum = 0 := by
  refine cancel (k := k) quad 800 (fun i => (high i).1)
    (fun n => (x (left n) * x (right n)) • v (out n)) _ (fun i => ?_) ps h
  obtain ⟨_,e,g⟩ := high i
  change (x (left (quad i)) * x (right (quad i))) • v (out (quad i)) = _
  rw [e]
  rcases g with f|f
  · have a : left (quad i) = i.2.1 := congrArg Prod.fst f
    have b : right (quad i) = i.2.2 := congrArg Prod.snd f
    rw [a,b] <;> rfl
  have a : left (quad i) = i.2.2 := congrArg Prod.fst f
  have b : right (quad i) = i.2.1 := congrArg Prod.snd f
  rw [a,b,mul_comm] <;> rfl

end LieCharTwo.TripleTerms
