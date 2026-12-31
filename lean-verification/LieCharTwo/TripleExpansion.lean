import LieCharTwo.TripleData

namespace LieCharTwo.TripleExpansion

open TripleParity TripleTerms TripleData

abbrev Slot := Fin 5
abbrev Tag := List Slot

def slotVar (m : Bool) (x : Slot) : Var :=
  if m then ⟨x.val+5, by omega⟩ else ⟨x.val, by omega⟩

def tags (x y z : Tag) (a : Fin 3) : Tag :=
  if a = 0 then y ++ z else if a = 1 then x ++ z else x ++ y

def row (x y z : Tag) (a b c : Letter) : List Linear :=
  (table a b c).flatMap fun t =>
    (tags x y z t.2.2).map (fun i => (t.1,slotVar t.2.1 i))

def nested (p : List Linear) (f : Letter → List Linear) : List Quad :=
  p.flatMap fun i => (f i.1).map (fun j => (j.1,i.2,j.2))

def cyclic (a b c : Letter) : List Linear :=
  row [0] [1] [2] a b c ++ row [1] [2] [0] b c a ++ row [0] [2] [1] a c b

def identity (a b c d e : Letter) : List Quad :=
  nested (row [2] [3] [4] c d e) (row [0] [1] [2,3,4] a b) ++
  nested (row [0] [1] [2] a b c) (fun u => row [0,1,2] [3] [4] u d e) ++
  nested (row [0] [1] [3] a b d) (fun u => row [2] [0,1,3] [4] c u e) ++
  nested (row [0] [1] [4] a b e) (row [2] [3] [0,1,4] c d)

def Test (a : Letter) := ∀ b c d e : Letter, mask quad (identity a b c d e) = 0

def Small (a b c : Letter) :=
  mask lin (row [0] [0] [2] a a c) = 0 ∧
  mask lin (row [0] [1] [0] a b a) = 0 ∧
  mask lin (cyclic a b c) = 0

theorem symmetry : ∀ a b c, mask lin (row [0] [1] [2] a b c ++ row [1] [0] [2] b a c) = 0 := by
  decide +kernel

theorem small : ∀ a b c, Small a b c := by unfold Small; decide +kernel

end LieCharTwo.TripleExpansion
