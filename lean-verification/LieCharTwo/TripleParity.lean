import LieCharTwo.PencilElimination

namespace LieCharTwo.TripleParity

variable {ι k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

def mask (key : ι → ℕ) : List ι → ℕ
  | [] => 0
  | a :: xs => 2^(key a) ^^^ mask key xs

theorem append (key : ι → ℕ) (xs ys : List ι) :
    mask key (xs ++ ys) = mask key xs ^^^ mask key ys := by
  induction xs with
  | nil => simp [mask]
  | cons a xs h => rw [List.cons_append,mask,h,mask,Nat.xor_assoc]

def eval (n : ℕ) (f : ℕ → V) (w : ℕ) := ∑ i ∈ Finset.range n, if w.testBit i then f i else 0

include k in
theorem add (n : ℕ) (f : ℕ → V) (w z : ℕ) :
    eval n f (w ^^^ z) = eval n f w + eval n f z := by
  rw [eval,eval,eval,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases w.testBit i <;> cases z.testBit i <;> simp [PencilElimination.twice (k := k)]

theorem unit (n : ℕ) (f : ℕ → V) (i : ℕ) (h : i < n) : eval n f (2^i) = f i := by
  simp [eval,Nat.testBit_two_pow,h]

include k in
theorem result (key : ι → ℕ) (n : ℕ) (bound : ∀ i, key i < n)
    (f : ℕ → V) (g : ι → V) (e : ∀ i, f (key i) = g i) (xs : List ι) :
    eval n f (mask key xs) = (xs.map g).sum := by
  induction xs with
  | nil => simp [mask,eval]
  | cons i xs h =>
    rw [mask,add (k := k),unit n f _ (bound i),e,h,List.map_cons,List.sum_cons]

include k in
theorem cancel (key : ι → ℕ) (n : ℕ) (bound : ∀ i, key i < n)
    (f : ℕ → V) (g : ι → V) (e : ∀ i, f (key i) = g i) (xs : List ι)
    (h : mask key xs = 0) : (xs.map g).sum = 0 := by
  rw [← result (k := k) key n bound f g e,h]
  simp [eval]

end LieCharTwo.TripleParity
