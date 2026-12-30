import Mathlib

namespace LieCharTwo.SixAction

abbrev I := Fin 6
abbrev J := Fin 15
abbrev V (k : Type*) := I → k

/-- Note 257 in the basis of check_six_action.py. Entry 6 denotes a zero row. -/
def data : J → I → Fin 7 :=
  ![![6,1,2,3,6,6], ![0,1,6,6,6,5], ![0,1,6,3,4,6],
    ![6,0,6,4,6,6], ![6,6,6,1,0,6], ![4,3,6,6,6,6],
    ![1,6,6,6,3,6], ![6,6,0,5,6,6], ![5,6,3,6,6,6],
    ![6,5,4,6,6,6], ![6,6,1,6,5,6], ![6,6,6,2,6,0],
    ![2,6,6,6,6,3], ![6,2,6,6,6,4], ![6,6,6,6,2,1]]

def row : J → I := ![2,5,4,1,3,0,0,2,0,1,2,3,0,1,4]
def col : J → I := ![2,5,4,0,1,4,1,0,5,5,1,2,2,2,2]

theorem pivots : ∀ i j : J, data j (row i) = (col i).castSucc ↔ j = i := by decide +kernel

variable {k : Type*} [Field k]

def get (v : V k) (s : Fin 7) := if h : s.val < 6 then v ⟨s.val,h⟩ else 0

def op (k : Type*) [Field k] (j : J) : Module.End k (V k) where
  toFun v i := get v (data j i)
  map_add' v w := by ext i; simp [get]; split <;> simp
  map_smul' c v := by ext i; simp [get]

theorem entry (i j : J) : op k j (Pi.single (col i) 1) (row i) = if j = i then 1 else 0 := by
  change get _ _ = _
  simp only [← pivots i j]
  unfold get
  split
  · simp [Pi.single_apply, Fin.ext_iff]
  · rename_i h
    rw [ite_eq_right (fun e => h (by rw [e]; exact (col i).isLt))]

theorem faithful (k : Type*) [Field k] : LinearIndependent k (op k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have t := congrArg (fun A : Module.End k (V k) => A (Pi.single (col i) 1) (row i)) hc
  simpa [LinearMap.sum_apply, Finset.sum_apply, entry] using t

/-- A word uses only the four operators numbered 3, 4, 8 and 12. -/
def pick : Fin 4 → J := ![3,4,8,12]

def nextRow (a : Fin 4) (s : Fin 7) : Fin 7 :=
  if h : s.val < 6 then data (pick a) ⟨s.val,h⟩ else 6

def route : List (Fin 4) → Fin 7 → Fin 7
  | [], s => s
  | a :: w, s => route w (nextRow a s)

def right : I → List (Fin 4) :=
  ![[3,2,1,0], [3,2,1], [3,2,1,0,3], [3,2], [3,2,0], [3,2,1,0,2]]

def left : I → List (Fin 4) :=
  ![[3,2,1,0], [0,3,2,1,0], [2,1,0], [1,0], [1,3,2,1,0], [3,1,0]]

set_option maxHeartbeats 2000000 in
theorem paths : ∀ i j r : I, route (left i ++ right j) r.castSucc =
    if r = i then j.castSucc else 6 := by decide +kernel

def word (k : Type*) [Field k] : List (Fin 4) → Module.End k (V k)
  | [] => 1
  | a :: w => op k (pick a) * word k w

theorem run (w : List (Fin 4)) (v : V k) (s : Fin 7) :
    get (word k w v) s = get v (route w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [route, ← ih]
    by_cases h : s.val < 6
    · rw [nextRow, dite_eq_left h, get, dite_eq_left h]
      rfl
    · rw [nextRow, dite_eq_right h, get, dite_eq_right h]
      rfl

theorem read (r : I) (v : V k) : get v r.castSucc = v r := by
  simp [get, r.isLt]

theorem unit_apply (i j : I) (v : V k) :
    word k (left i ++ right j) v = Pi.single i (v j) := by
  ext r
  rw [← read r (word k (left i ++ right j) v), run, paths, Pi.single_apply]
  split
  · exact read j v
  · rfl

theorem expand (v : V k) : ∑ i, v i • (Pi.single i (1:k) : V k) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem full (S : Subalgebra k (Module.End k (V k)))
    (h : ∀ a, op k (pick a) ∈ S) : S = ⊤ := by
  have hw (w) : word k w ∈ S := by
    induction w with
    | nil => exact S.one_mem
    | cons a w ih => exact S.mul_mem (h a) ih
  apply top_unique
  intro T _
  have he : T = ∑ j : I, ∑ i : I, T (Pi.single j 1) i • word k (left i ++ right j) := by
    apply LinearMap.ext
    intro v
    funext r
    conv_lhs => rw [← expand v, map_sum]
    simp [LinearMap.sum_apply, Finset.sum_apply, unit_apply, Pi.single_apply, mul_comm]
  rw [he]
  exact S.sum_mem fun j _ => S.sum_mem fun i _ => S.smul_mem (hw _) _

theorem irreducible (W : Submodule k (V k))
    (h : ∀ a, ∀ v ∈ W, op k (pick a) v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases z : W = ⊥
  · exact .inl z
  right
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := not_forall.mp (fun h => nv (funext h))
  have hw (w) : word k w v ∈ W := by
    induction w with
    | nil => exact hv
    | cons a w ih => exact h a _ ih
  have e (i : I) : Pi.single i (1:k) ∈ W := by
    have g := W.smul_mem (v j)⁻¹ (hw (left i ++ right j))
    rw [unit_apply] at g
    convert g using 1
    ext l
    simp [Pi.single_apply, hj]
  apply top_unique
  intro x _
  rw [← expand x]
  exact W.sum_mem fun i _ => W.smul_mem _ (e i)

theorem dimension (S : Subalgebra k (Module.End k (V k)))
    (h : ∀ a, op k (pick a) ∈ S) : Module.finrank k S = 36 := by
  rw [full S h]
  change Module.finrank k (⊤ : Submodule k (Module.End k (V k))) = 36
  rw [finrank_top, Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin]

/-- Negative part with central generator rescaled by field code 5. -/
def form (x y : V k) :=
  x 0*y 3 + x 1*y 4 + x 2*y 5 - x 3*y 0 - x 4*y 1 - x 5*y 2

theorem alternating (x : V k) : form x x = 0 := by unfold form; ring

theorem nondegenerate (x : V k) (h : ∀ y, form x y = 0) : x = 0 := by
  ext i
  fin_cases i
  · simpa [form] using h ![0,0,0,1,0,0]
  · simpa [form] using h ![0,0,0,0,1,0]
  · simpa [form] using h ![0,0,0,0,0,1]
  · simpa [form] using h ![1,0,0,0,0,0]
  · simpa [form] using h ![0,1,0,0,0,0]
  · simpa [form] using h ![0,0,1,0,0,0]

abbrev Neg (k : Type*) := k × V k

def bracket (x y : Neg k) : Neg k := (form x.2 y.2, 0)

theorem central (x : Neg k) : (∀ y, bracket x y = 0) ↔ x.2 = 0 := by
  constructor
  · intro h
    exact nondegenerate _ fun y => congrArg Prod.fst (h (0,y))
  · intro h y
    exact Prod.ext (by simp [bracket, form, h]) rfl

theorem derived (x : Neg k) : (∃ u v, bracket u v = x) ↔ ∀ y, bracket x y = 0 := by
  rw [central]
  constructor
  · rintro ⟨u,v,rfl⟩
    rfl
  · intro h
    refine ⟨(0, ![1,0,0,0,0,0]), (0, ![0,0,0,x.1,0,0]), Prod.ext ?_ h.symm⟩
    simp [bracket, form]

/-- Use local instances so the usual product instances are unaffected. -/
@[instance_reducible] def heisenberg (k : Type*) [Field k] : LieRing (Neg k) where
  bracket := bracket
  add_lie x y z := by
    change bracket (x+y) z = bracket x z + bracket y z
    ext <;> simp [bracket, form]; ring
  lie_add x y z := by
    change bracket x (y+z) = bracket x y + bracket x z
    ext <;> simp [bracket, form]; ring
  lie_self x := Prod.ext (alternating x.2) rfl
  leibniz_lie x y z := by
    change bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z)
    ext <;> simp [bracket, form]

attribute [local instance] heisenberg

@[instance_reducible] def negative (k : Type*) [Field k] : LieAlgebra k (Neg k) where
  toModule := inferInstanceAs (Module k (k × V k))
  lie_smul t x y := by
    change bracket x (t • y) = t • bracket x y
    ext <;> simp [bracket, form]; ring

theorem dim_neg (k : Type*) [Field k] : Module.finrank k (Neg k) = 7 := by
  simp [Neg, V, I, Module.finrank_prod]

end LieCharTwo.SixAction
