import LieCharTwo.SpecialIdeal

namespace LieCharTwo.PlaneSection

open Module FanoDirections PencilLabels PencilTwist PencilSwitch PencilTable SpecialSizes SpecialIdeal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} {t : L}

structure Axis (G : Grading W) (i j l : I) (t : L) : Prop where
  free : Free i j l
  tor : t ∈ W 0
  one : G.χ i t = 1
  a : G.χ j t = 0
  b : G.χ l t = 0

variable (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3) (p : Axis G i j l t)

omit [FiniteDimensional k L] in
include p in
theorem binary : Binary G i t := by
  have z := G.add _ p.tor 0 0
  rw [zero_add,PencilElimination.twice (k := k)] at z
  refine ⟨p.tor,p.one,z,?_⟩
  intro r
  rcases PencilZero.span _ _ _ p.free r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [G.add _ p.tor,z,p.one,p.a,p.b,add_zero] <;> simp

include h in
theorem coords (g : Free i j l) (a b c : k) :
    ∃ x ∈ W 0, G.χ i x = a ∧ G.χ j x = b ∧ G.χ l x = c := by
  let f := ((G.χ i).prod ((G.χ j).prod (G.χ l))).comp (W 0).subtype
  have dim : finrank k (W 0) = finrank k (k × k × k) := by simp [finrank_prod,h]
  have inj : Function.Injective f := by
    intro x y e
    change (G.χ i x,G.χ j x,G.χ l x) = (G.χ i y,G.χ j y,G.χ l y) at e
    rw [Prod.mk.injEq,Prod.mk.injEq] at e
    exact Subtype.ext (CentralLocal.sep G g x.property y.property e.1 e.2.1 e.2.2)
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj (a,b,c)
  exact ⟨x,x.property,congrArg Prod.fst hx,congrArg (fun z => z.2.1) hx,congrArg (fun z => z.2.2) hx⟩

include p s in
theorem cover {u : L} (hu : u ∈ central k t) : u ∈ W 0 ⊔ W j ⊔ W l ⊔ W (j+l) := by
  change u ∈ eig t (0 : k) at hu
  rw [(identify_of_binary G s (binary G p)).1] at hu
  suffices piece W (fun r => G.χ r t = 0) ≤ W 0 ⊔ W j ⊔ W l ⊔ W (j+l) from this hu
  apply iSup_le
  rintro ⟨r,e⟩
  change W r ≤ _
  rcases PencilZero.span _ _ _ p.free r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  · exact (one_ne_zero (p.one.symm.trans e)).elim
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_left le_sup_right
  · rw [G.add _ p.tor,p.one,p.a,add_zero] at e; exact (one_ne_zero e).elim
  · rw [G.add _ p.tor,p.one,p.b,add_zero] at e; exact (one_ne_zero e).elim
  · exact le_sup_right
  rw [G.add _ p.tor,G.add _ p.tor,p.one,p.a,p.b,add_zero,add_zero] at e
  exact (one_ne_zero e).elim

end LieCharTwo.PlaneSection
