import LieCharTwo.PackedEight

namespace LieCharTwo.SparseEight

open PackedEight
open PairMinor (val val_plus val_times)

abbrev I := Fin 59
abbrev Data := I → ℕ × ℕ × ℕ

def entry (u : ℕ) (j : I) := (u >>> (9*j.val)) % 512

def read (T : Data) (i j : I) : Row :=
  (entry (T i).1 j,entry (T i).2.1 j,entry (T i).2.2 j)

def axis (i : I) : Row := (2^i.val,0,0)

def factor (a : ℕ) : Row := (a,a >>> 1,a >>> 2)

def term (a : ℕ) (f : I → Row) := scale (factor a) 0 (f (Fin.ofNat 59 (a >>> 3)))

def run (r : Row) (f : I → Row) := add (term r.1 f) (add (term r.2.1 f) (term r.2.2 f))

def pack (r : Row) := run r axis

def cols (T : Data) (i j : I) := pack (read T i j)

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

def vec (v : Row) : I → k := fun i => val z (PackedEight.get v i.val)

omit [CharP k 2] in
theorem zero : vec z (0,0,0) = 0 := by funext i; simp [vec,PackedEight.get,PackedEight.code]; rfl

omit [CharP k 2] in
theorem unit (i : I) : vec z (axis i) = Pi.single i 1 := by
  funext j
  simp only [vec,axis,PackedEight.get,Nat.testBit_two_pow,Nat.zero_testBit,Fin.val_inj]
  by_cases e : j = i
  · subst j; simp [PackedEight.code]; rfl
  simp [e,Ne.symm e,PackedEight.code]; rfl

theorem sum (a b : Row) : vec z (add a b) = vec z a + vec z b := by
  funext j
  simp only [vec,get_add,val_plus,Pi.add_apply]

include hz in
theorem mul (a b : Row) (i : ℕ) : vec z (scale a i b) = val z (PackedEight.get a i) • vec z b := by
  funext j
  simp only [vec,get_scale,val_times z hz,Pi.smul_apply,smul_eq_mul]

include hz in
theorem linear (A : Module.End k (I → k)) (f : I → Row)
    (h : ∀ i, A (Pi.single i 1) = vec z (f i)) (r : Row) : A (vec z (pack r)) = vec z (run r f) := by
  simp only [pack,run,term,sum,mul z hz,unit,map_add,map_smul,h]

variable (T : Data)

def twice (i j l : I) := run (read T j l) (cols T i)

def cyclic (i j l : I) := add (twice T i j l) (add (twice T j l i) (twice T l i j))

noncomputable def bracket : (I → k) →ₗ[k] (I → k) →ₗ[k] (I → k) :=
  (Pi.basisFun k I).constr k fun i => (Pi.basisFun k I).constr k fun j => vec z (cols T i j)

omit [CharP k 2] in
theorem basis (i j : I) : bracket z T (Pi.single i 1) (Pi.single j 1) = vec z (cols T i j) := by
  rw [← Pi.basisFun_apply (R := k) (η := I) i,← Pi.basisFun_apply (R := k) (η := I) j,
    bracket,Module.Basis.constr_basis,Module.Basis.constr_basis]

include hz in
theorem nested (i j l : I) : bracket z T (Pi.single i 1) (bracket z T (Pi.single j 1) (Pi.single l 1)) =
    vec z (twice T i j l) := by
  rw [basis,cols,linear z hz _ (cols T i) (basis z T i)]
  rfl

include hz in
theorem jacobi (i j l : I) (h : cyclic T i j l = (0,0,0)) :
    bracket z T (Pi.single i 1) (bracket z T (Pi.single j 1) (Pi.single l 1)) +
    (bracket z T (Pi.single j 1) (bracket z T (Pi.single l 1) (Pi.single i 1)) +
    bracket z T (Pi.single l 1) (bracket z T (Pi.single i 1) (Pi.single j 1))) = 0 := by
  unfold cyclic at h
  simp only [nested z hz,← sum,h,zero]

include hz in
theorem square (i : I) (s : Row) (h : ∀ j, twice T i i j = run s (fun a => cols T a j)) :
    ∀ x, bracket z T (Pi.single i 1) (bracket z T (Pi.single i 1) x) = bracket z T (vec z (pack s)) x := by
  suffices (bracket z T (Pi.single i 1)).comp (bracket z T (Pi.single i 1)) = bracket z T (vec z (pack s)) from
    fun x => LinearMap.congr_fun this x
  apply (Pi.basisFun k I).ext
  intro j
  rw [Pi.basisFun_apply,LinearMap.comp_apply,nested z hz,h]
  exact (linear z hz ((bracket z T).flip (Pi.single j 1)) (fun a => cols T a j) (fun a => basis z T a j) s).symm

end LieCharTwo.SparseEight
