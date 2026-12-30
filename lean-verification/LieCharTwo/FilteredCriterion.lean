import LieCharTwo.FilteredSix
import LieCharTwo.RelativeMaps

namespace LieCharTwo.FilteredCriterion

open Module LinearMap Corrections FilteredDefect FilteredOrder FilteredLift RelativeMaps FilteredSix

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  {p : Flag k V} {T : Submodule k V} {D : V → End k V} {A B : C2 k V}
  (a : Law T D A) (b : Law T D B) (m : two p 0 A) (h : two p 1 (B-A))
  {t : V} (ht : t ∈ T) (deg : Degree p (D t))

omit [CharP k 2] in
include a b m h ht deg in
theorem first : B-A ∈ binary T D ∧ two p 2 (B-A) ∧ three p 3 (d2 A (B-A)) := by
  have e : defect A B 1 = B-A := by ext x y; simp [eval]
  have r := admissible a b 1 (by simp)
  rw [e] at r
  have g : two p 2 (B-A) := parity ht deg 1 (by simp) _ r h
  refine ⟨r,g,?_⟩
  have z : two p 1 (A-A) := by intro i j x hx y hy; simp
  have u : one p 1 ((1 : End k V)-1) := by intro i x _; simp
  rw [← e]
  exact closed a.jac b.jac z h m u (by rw [e]; exact g)

/- Use the full first law as reference. Only its leading terms enter the complex. -/
include a b m h ht deg in
theorem comparison [FiniteDimensional k V] (v : Faithful p A)
    (four : ExactAt p A (unary T D) (binary T D) 4)
    (match2 : ∃ f ∈ unary T D, one p 2 f ∧ two p 3 (B-A + d1 A f)) :
    ∃ U : V ≃ₗ[k] V, (∀ t ∈ T, U t = t) ∧ ∀ x y, U (A x y) = B (U x) (U y) := by
  obtain ⟨f,r,g,w⟩ := match2
  have z : two p 1 (A-A) := by intro i j x hx y hy; simp
  obtain ⟨U,hu,_,e⟩ := FilteredLift.lift a.jac b.jac z h m (admissible a b)
    (initial z h m f r g w) (RelativeMaps.odd ht deg) four (exact_six v _ _)
  exact ⟨U,fun t ht => sub_eq_zero.mp (hu t ht).1,e⟩

end LieCharTwo.FilteredCriterion
