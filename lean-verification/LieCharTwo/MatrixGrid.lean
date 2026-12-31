import LieCharTwo.MatrixTransport

namespace LieCharTwo.MatrixGrid

open Module LinearMap MatrixRows MatrixTransport Transvections FirstPolar

variable {k E I : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  (B : LinearMap.BilinForm k E) (dual : ∀ v, v ≠ 0 → ∃ z, B z v = 1)
  (sym : ∀ u v, B u v = B v u)
  (P Q R : I → End k E) (i j m : I → I) (a : I)

structure Grid : Prop where
  one : ∀ x, Edge B (P x+Q x) (P (i x)+Q (i x))
  two : ∀ x, Edge B (P x+Q x) (P (j x)+Q (j x))
  three : ∀ x, Edge B (P x+R x) (P (m x)+R (m x))
  four : ∀ x, Edge B (Q x+R x) (Q (m x)+R (m x))
  step : ∀ x, j (i x) = m x
  cover : ∀ x y, y = x ∨ y = i x ∨ y = j x ∨ y = m x

variable {P Q R i j m} (g : Grid B P Q R i j m)

include sym g in
theorem loop : Edge B (P a+Q a) (P a+Q a) := by
  have t := g.two (i a)
  rw [g.step] at t
  exact MatrixTransport.square B sym (g.one a) t (g.three a) (g.four a)

include sym g in
theorem line : ∃ c : k, ∀ u v, pol (fun x => B ((P a+Q a) x) x) u v = c * B u v :=
  polar B (loop B sym a g)

include dual sym g in
theorem constant (b : I) : ∃ c : k, (P a+Q a) + (P b+Q b) = c • (1 : End k E) := by
  apply MatrixTransport.scalar B dual sym (loop B sym a g)
  rcases g.cover a b with rfl|rfl|rfl|rfl
  · exact loop B sym _ g
  · exact g.one _
  · exact g.two _
  · exact diagonal_step B (g.three _) (g.four _)

include dual sym g in
theorem normalize (h : ∀ u, B ((P a+Q a) u) u = 0) :
    ∃ (D : End k E) (c : I → k), (∀ u, B (D u) u = 0) ∧ c a = 0 ∧
      ∀ b, Q b + P b + D = c b • (1 : End k E) := by
  classical
  choose c e using constant B dual sym a g
  refine ⟨P a+Q a,fun b => if b = a then 0 else c b,h,by simp,fun b => ?_⟩
  rw [add_comm (Q b),add_comm]
  dsimp only
  split
  · subst b; rw [twice (k := k),zero_smul]
  · exact e b

theorem third (s t : k) (n : s+t ≠ 0) (h : ∀ u, B ((P a+Q a) u) u = 0)
    (r : ∀ u, weighted B (P a) (Q a) (R a) s t u = 0) (u : E) : B ((P a+R a) u) u = 0 := by
  have e := h u
  have f := r u
  simp only [weighted,LinearMap.add_apply,map_add] at e f ⊢
  apply mul_left_cancel₀ n
  rw [mul_zero]
  linear_combination f - t * e + t * twice (k := k) (B (P a u) u)

/- Work on a subset without reducing an ambient matrix entry at a subtype projection. -/
variable (H : I → Prop) (A D F : I → End k E) {u v w : Subtype H → Subtype H}
  (t : Grid B (fun x : Subtype H => A x.val) (fun x => D x.val) (fun x => F x.val) u v w)

include sym t in
theorem restricted_line (ha : H a) (q : E → k) (e : ∀ x, q x = B ((A a + D a) x) x) :
    ∃ c : k, ∀ x y, pol q x y = c * B x y := by
  rw [funext e]
  exact line B sym (⟨a,ha⟩ : Subtype H) t

include dual sym t in
theorem restricted_normal (ha : H a) (e : ∀ x, B ((A a+D a) x) x = 0) :
    ∃ T : End k E, (∀ x, B (T x) x = 0) ∧ ∃ c : I → k, c a = 0 ∧
      ∀ b, H b → D b + A b + T = c b • (1 : End k E) := by
  classical
  obtain ⟨T,c,d,h,r⟩ := normalize B dual sym (⟨a,ha⟩ : Subtype H) t e
  refine ⟨T,d,fun b => if z : H b then c ⟨b,z⟩ else 0,?_,fun b hb => ?_⟩
  · simpa only [dif_pos ha] using h
  simpa only [dif_pos hb] using r ⟨b,hb⟩

end LieCharTwo.MatrixGrid
