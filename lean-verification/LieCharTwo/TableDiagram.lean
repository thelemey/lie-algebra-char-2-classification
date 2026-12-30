import LieCharTwo.PlaneLie
import LieCharTwo.SpinRelations

namespace LieCharTwo.TableDiagram

open Module PlaneData PlaneBits SpinRelations

attribute [local instance] PlaneLie.ring PlaneLie.algebra

def d (i : Fin 6) : I := ![4,5,6,7,8,9] i
def u (i : Fin 4) : I := ![10,14,18,22] i
def r (i : Fin 4) : I := ![11,15,19,23] i
def v (b : Bool) (i : Fin 4) : I := if b then ![13,17,21,25] i else ![12,16,20,24] i

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem cover : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (∃ j, i = d j) ∨ (∃ j, i = u j) ∨
    (∃ j, i = r j) ∨ ∃ b j, i = v b j := by decide +kernel

theorem outer : ∀ j b i, ∀ x : I, x = u j ∨ x = r j →
    br x (v b i) = 26 ∨ br x (v b i) = 1 ∨ br x (v b i) = 27 ∨ ∃ l, br x (v b i) = (d l).val := by
  decide +kernel

variable (k : Type*) [Field k] [CharP k 2]

theorem hit {i j l : I} (h : br i j = l.val) : ⁅e k i,e k j⁆ = e k l := by
  rw [PlaneLie.table,h,single]

theorem nil {i j : I} (h : br i j = 26) : ⁅e k i,e k j⁆ = 0 :=
  (PlaneLie.table k i j).trans ((congrArg (fun x => vec k (mask x)) h).trans (zero k))

theorem outer_lie (j : Fin 4) (b : Bool) (i : Fin 4) (x : I) (h : x = u j ∨ x = r j) :
    ⁅e k x,e k (v b i)⁆ = 0 ∨ ⁅e k x,e k (v b i)⁆ = e k 1 ∨
    ⁅e k x,e k (v b i)⁆ = e k 0 + e k 1 ∨ ∃ l, ⁅e k x,e k (v b i)⁆ = e k (d l) := by
  rcases outer j b i x h with a|a|a|⟨l,a⟩
  · exact Or.inl (nil k a)
  · exact Or.inr (Or.inl (hit k (l := 1) a))
  · exact Or.inr (Or.inr (Or.inl (by rw [PlaneLie.table,a]; exact double k)))
  exact Or.inr (Or.inr (Or.inr ⟨l,hit k a⟩))

noncomputable def diagram : Diagram k (I → k) where
  t := e k 1
  f := e k 2
  h := e k 0
  g := e k 3
  d i := e k (d i)
  u i := e k (u i)
  r i := e k (r i)
  v b i := e k (v b i)
  tf := hit k (by decide)
  uf := fun i => nil k ((show ∀ j, br (u j) 2 = 26 by decide +kernel) i)
  rf := fun i => nil k ((show ∀ j, br (r j) 2 = 26 by decide +kernel) i)
  ut := fun i => nil k ((show ∀ j, br (u j) 1 = 26 by decide +kernel) i)
  tr := fun i => hit k ((show ∀ j, br 1 (r j) = (r j).val by decide +kernel) i)
  uu := fun i j => nil k ((show ∀ a b, br (u a) (u b) = 26 by decide +kernel) i j)
  rr := fun i j => nil k ((show ∀ a b, br (r a) (r b) = 26 by decide +kernel) i j)
  ur := by
    intro i j
    rw [PlaneLie.table,show br (u i) (r j) = if i = j then 2 else 26 from
      (show ∀ a b, br (u a) (r b) = if a = b then 2 else 26 by decide +kernel) i j]
    split
    · exact single k 2
    exact zero k
  fd := fun i => nil k ((show ∀ j, br 2 (d j) = 26 by decide +kernel) i)
  td := fun i => hit k ((show ∀ j, br 1 (d j) = (d j).val by decide +kernel) i)
  ud := by
    intro i j
    rcases (show ∀ a b, br (u a) (d b) = 26 ∨ ∃ l, br (u a) (d b) = (r l).val by decide +kernel) i j
      with h|⟨l,h⟩
    · exact Or.inl (nil k h)
    exact Or.inr ⟨l,hit k h⟩
  rd := by
    intro i j
    rcases (show ∀ a b, br (r a) (d b) = 26 ∨ ∃ l, br (r a) (d b) = (u l).val by decide +kernel) i j
      with h|⟨l,h⟩
    · exact Or.inl (nil k h)
    exact Or.inr ⟨l,hit k h⟩
  dd := hit k (by decide)
  hf := nil k (by decide)
  hv := fun b i => hit k ((show ∀ t j, br 0 (v t j) = (v t j).val by decide +kernel) b i)
  tv := by
    intro b i
    exact ((show ∀ t j, br 1 (v t j) = 26 ∨ br 1 (v t j) = (v t j).val by decide +kernel) b i).imp
      (nil k) (hit k)
  fv := by
    intro b i
    exact ((show ∀ t j, br 2 (v t j) = (u j).val ∨ br 2 (v t j) = (r j).val by decide +kernel) b i).imp
      (hit k) (hit k)
  uv := by
    intro j b i x hx
    change x = e k (u j) ∨ x = e k (r j) at hx
    rcases hx with h|h
    · rw [show x = e k (u j) from h]; exact outer_lie k j b i (u j) (Or.inl rfl)
    rw [show x = e k (r j) from h]; exact outer_lie k j b i (r j) (Or.inr rfl)
  vv := hit k (by decide)
  span := by
    intro S h t f g D U R V
    apply top_unique
    rw [← (e k).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases cover i with rfl|rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨b,j,rfl⟩
    · exact h
    · exact t
    · exact f
    · exact g
    · exact D j
    · exact U j
    · exact R j
    exact V b j

end LieCharTwo.TableDiagram
