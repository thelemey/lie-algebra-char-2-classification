import LieCharTwo.OddRelations

namespace LieCharTwo.FiveLayers

open Module OddGlobal

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  {A B C S O Y M U : Submodule k L}

structure Laws (S O Y M U : Submodule k L) : Prop where
  co : IsCompl S O
  uy : U ≤ Y
  ys : Y ≤ S
  mo : M ≤ O
  so : Rel S O O
  yy : Rel Y Y Y
  yu : Rel Y U U
  ym : Rel Y M M
  us : Rel U S Y
  uu : Rel U U ⊥
  uo : Rel U O M
  mix : Rel M O Y
  mm : Rel M M U
  um : Rel U M ⊥

/-- The extension is constant on both tails. -/
def F (O Y M U : Submodule k L) (n : ℤ) :=
  if n ≤ -2 then ⊤ else if n = -1 then Y ⊔ O else if n = 0 then Y ⊔ M else
  if n = 1 then M ⊔ U else if n = 2 then U else ⊥

variable (p : Laws S O Y M U)
local notation "f" => F O Y M U

include p in
theorem anti : Antitone f := by
  have a : M ⊔ U ≤ Y ⊔ M := sup_le le_sup_right (p.uy.trans le_sup_left)
  have b : Y ⊔ M ≤ Y ⊔ O := sup_le_sup_left p.mo _
  have c : U ≤ M ⊔ U := le_sup_right
  intro i j h
  unfold F
  split_ifs <;> first
    | exact le_top | exact bot_le | exact le_rfl | exact a | exact b | exact c
    | exact a.trans b | exact c.trans a | exact c.trans (a.trans b) | omega

theorem swap (h : Rel A B C) : Rel B A C := by
  intro x hx y hy
  rw [← lie_skew]
  exact C.neg_mem (h _ hy _ hx)

theorem enlarge {D : Submodule k L} (h : Rel A B C) (le : C ≤ D) : Rel A B D :=
  fun x hx y hy => le (h x hx y hy)

theorem sum {D : Submodule k L} (a : Rel A B C) (d : Rel D B C) : Rel (A ⊔ D) B C := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_lie]
  exact C.add_mem (a _ hu _ hy) (d _ hv _ hy)

include p in
theorem left (i j : ℤ) (s : Rel S B (f (-2+j))) (o : Rel O B (f (-1+j)))
    (y : Rel Y B (f (0+j))) (m : Rel M B (f (1+j))) (u : Rel U B (f (2+j))) :
    Rel (f i) B (f (i+j)) := by
  by_cases a : i ≤ -2
  · have e : f i = S ⊔ O := by rw [p.co.sup_eq_top,F,ite_eq_left a]
    rw [e]
    exact sum (enlarge s (anti p (by omega))) (enlarge o (anti p (by omega)))
  have b : i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i > 2 := by omega
  rcases b with rfl|rfl|rfl|rfl|b
  · exact sum (enlarge y (anti p (by omega))) o
  · exact sum y (enlarge m (anti p (by omega)))
  · exact sum m (enlarge u (anti p (by omega)))
  · exact u
  have e : f i = ⊥ := by unfold F; split_ifs <;> first | rfl | omega
  rw [e]
  intro x hx v _
  rw [show x = 0 from hx,zero_lie]
  exact Submodule.zero_mem _

include p in
theorem right (i j : ℤ) (s : Rel A S (f (-2+i))) (o : Rel A O (f (-1+i)))
    (y : Rel A Y (f (0+i))) (m : Rel A M (f (1+i))) (u : Rel A U (f (2+i))) :
    Rel A (f j) (f (i+j)) := by
  rw [add_comm]
  exact swap (left p j i (swap s) (swap o) (swap y) (swap m) (swap u))

include p in
theorem bracket (i j : ℤ) : Rel (f i) (f j) (f (i+j)) := by
  have t {X Z : Submodule k L} : Rel X Z ⊤ := fun _ _ _ _ => trivial
  have sm : Rel S M O := fun x hx y hy => p.so _ hx _ (p.mo hy)
  have yo : Rel Y O O := fun x hx y hy => p.so _ (p.ys hx) _ hy
  apply left p
  · exact right p _ _ t t t (enlarge sm le_sup_right) (enlarge (swap p.us) le_sup_left)
  · exact right p _ _ t t (enlarge (swap yo) le_sup_right) (enlarge (swap p.mix) le_sup_left)
      (enlarge (swap p.uo) le_sup_left)
  · exact right p _ _ t (enlarge yo le_sup_right) (enlarge p.yy le_sup_left)
      (enlarge p.ym le_sup_left) p.yu
  · exact right p _ _ (enlarge (swap sm) le_sup_right) (enlarge p.mix le_sup_left)
      (enlarge (swap p.ym) le_sup_left) p.mm (swap p.um)
  · exact right p _ _ (enlarge p.us le_sup_left) (enlarge p.uo le_sup_left) (swap p.yu) p.um p.uu

end LieCharTwo.FiveLayers
