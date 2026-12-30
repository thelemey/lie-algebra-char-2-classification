import LieCharTwo.SparseEight

namespace LieCharTwo.SparsePairs

open PackedEight SparseEight
open PairMinor (F val val_plus)

abbrev A := Fin 7
abbrev J := Fin 3
abbrev Chunk := Row × Row

def bit (a : A) (j : J) := (a.val+1).testBit j.val

def evaluate (v : Chunk) (f : I → Row) := add (run v.1 f) (run v.2 f)

def out (v : Chunk) := evaluate v axis

def pair (T : Data) (u v : Chunk) := evaluate u (fun i => evaluate v (cols T i))

def combine (g : J → Row) (j : F) (t : J → Row) :=
  add (scale (g 0) j.val (t 0)) (add (scale (g 1) j.val (t 1)) (scale (g 2) j.val (t 2)))

def gram (g : J → Row) (a : A) :=
  add (pick (bit a 0) (g 0)) (add (pick (bit a 1) (g 1)) (pick (bit a 2) (g 2)))

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

include hz in
theorem act (B : Module.End k (I → k)) (f : I → Row)
    (h : ∀ i, B (Pi.single i 1) = vec z (f i)) (u : Chunk) : B (vec z (out u)) = vec z (evaluate u f) := by
  change B (vec z (add (pack u.1) (pack u.2))) = _
  rw [SparseEight.sum,map_add,linear z hz B f h,linear z hz B f h,evaluate,SparseEight.sum]

include hz in
theorem bracket (T : Data) (u v : Chunk) :
    SparseEight.bracket z T (vec z (out u)) (vec z (out v)) = vec z (pair T u v) := by
  apply act z hz ((SparseEight.bracket z T).flip (vec z (out v))) (fun i => evaluate v (cols T i)) _ u
  intro i
  exact act z hz _ (cols T i) (SparseEight.basis z T i) v

include hz in
theorem combination (g : J → Row) (j : F) (t : J → Row) :
    vec z (combine g j t) = ∑ i, val z (PackedEight.get (g i) j.val) • vec z (t i) := by
  simp [combine,SparseEight.sum,SparseEight.mul z hz,Fin.sum_univ_succ,J]

omit [CharP k 2] in
theorem select (b : Bool) (x : Row) : vec z (pick b x) = if b then vec z x else 0 := by
  cases b <;> simp [pick,SparseEight.zero]

theorem pairing (g : J → Row) (a : A) (j : F) : val z (PackedEight.get (gram g a) j.val) =
    ∑ i : J, if bit a i then val z (PackedEight.get (g i) j.val) else 0 := by
  have p (b : Bool) (r : Row) : val z (PackedEight.get (pick b r) j.val) = if b then val z (PackedEight.get r j.val) else 0 := by
    rw [get_pick]; split <;> rfl
  simp only [gram,get_add,val_plus,p,J,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

abbrev Idx := J ⊕ (A × F)

def encode : Idx → I
  | .inl j => Fin.ofNat 59 j.val
  | .inr (a,i) => Fin.ofNat 59 (3 + 8*a.val + i.val)

def decode (i : I) : Idx :=
  if i.val < 3 then .inl (Fin.ofNat 3 i.val)
  else .inr (Fin.ofNat 7 ((i.val-3)/8),Fin.ofNat 8 (i.val-3))

theorem left : ∀ i, decode (encode i) = i := by decide +kernel

theorem right : ∀ i, encode (decode i) = i := by decide +kernel

def order : Idx ≃ I := ⟨encode,decode,left,right⟩

def assemble {V : Type*} (t : J → V) (v : A → F → V) : Idx → V
  | .inl j => t j
  | .inr (a,i) => v a i

def rows (t : J → Chunk) (v : A → F → Chunk) (i : I) := out (assemble t v (decode i))

end LieCharTwo.SparsePairs
