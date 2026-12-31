import LieCharTwo.CharacterNormalize
import LieCharTwo.SpinModule
import LieCharTwo.ProportionalForms

namespace LieCharTwo.NormalAction

open Module LinearMap PlaneData PlaneBits SpinRelations TableDiagram

attribute [local instance] PlaneLie.ring PlaneLie.algebra

variable {k S V : Type*} [Field k] [CharP k 2] [LieRing S] [LieAlgebra k S]
  [AddCommGroup V] [Module k V] (A : S →ₗ[k] End k V)

structure Character (χ : S →ₗ[k] k) : Prop where
  lie : ∀ x y, A ⁅x,y⁆ = A x * A y - A y * A x
  nz : χ ≠ 0
  square : ∀ x y : S, (∀ w : S, ⁅x,⁅x,w⁆⁆ = ⁅y,w⁆) →
    A x ^ 2 = A y + χ x ^ 2 • (1 : End k V)

noncomputable def read (E : (I → k) ≃ₗ⁅k⁆ S) := A.comp E.toLinearEquiv.toLinearMap

variable {χ : S →ₗ[k] k} (h : Character A χ) (E : (I → k) ≃ₗ⁅k⁆ S)

include h in
theorem square (i : I) : read A E (e k i) * read A E (e k i) =
    A (E (vec k (mask (tor i)))) + χ (E (e k i)) ^ 2 • (1 : End k V) := by
  change A (E (e k i)) * A (E (e k i)) = _
  rw [← pow_two]
  apply h.square
  intro w
  obtain ⟨x,rfl⟩ := E.surjective w
  have l (y z : I → k) : E ⁅y,z⁆ = ⁅E y,E z⁆ := LieHom.map_lie E.toLieHom y z
  change ⁅E (e k i),⁅E (e k i),E x⁆⁆ = ⁅E (vec k (mask (tor i))),E x⁆
  rw [← l,← l,← l,PlaneLie.squares]

include h in
theorem normalized (f : χ (E (e k 2)) = 1) (t : χ (E (e k 1)) = 0)
    (δ : ∀ i, χ (E (e k (d i))) = 0) (p : ∀ i, χ (E (e k (u i))) = 0)
    (q : ∀ i, χ (E (e k (r i))) = 0) : Normal (diagram k) (read A E) := by
  have vanish (i : I) (m : tor i = 26) (n : χ (E (e k i)) = 0) :
      read A E (e k i) * read A E (e k i) = 0 := by
    rw [square A h E,m,show mask 26 = 0 by rfl,zero,map_zero,map_zero,n]; simp
  constructor
  · intro x y
    change A (E x) * A (E y) = A (E y) * A (E x) + A (E ⁅x,y⁆)
    rw [show E ⁅x,y⁆ = ⁅E x,E y⁆ from LieHom.map_lie E.toLieHom x y,h.lie]; abel
  · change read A E (e k 2) * read A E (e k 2) = 1
    rw [square A h E,show vec k (mask (tor 2)) = 0 from zero k,map_zero,map_zero,f]; simp
  · change read A E (e k 1) * read A E (e k 1) = A (E (e k 1))
    rw [square A h E,show vec k (mask (tor 1)) = e k 1 from single k 1,t]; simp
  · exact fun i => vanish _ ((show ∀ j, tor (d j) = 26 by decide +kernel) i) (δ i)
  · exact fun i => vanish _ ((show ∀ j, tor (u j) = 26 by decide +kernel) i) (p i)
  exact fun i => vanish _ ((show ∀ j, tor (r j) = 26 by decide +kernel) i) (q i)

include h E in
theorem obtain_normal [IsAlgClosed k] : ∃ U : (I → k) ≃ₗ⁅k⁆ S, Normal (diagram k) (read A U) := by
  let ψ := χ.comp E.toLinearEquiv.toLinearMap
  have n : ψ ≠ 0 := by
    intro g
    apply h.nz
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := E.surjective x
    exact LinearMap.congr_fun g v
  obtain ⟨V,f,t,d,u,r⟩ := CharacterNormalize.normalize ψ n
  exact ⟨V.trans E,normalized A h (V.trans E) f t d u r⟩

include h E in
theorem irreducible [IsAlgClosed k] [FiniteDimensional k V] (dim : finrank k V = 32) :
    ProportionalForms.Irreducible (fun x => A x) := by
  obtain ⟨U,u⟩ := obtain_normal A h E
  exact fun M m => SpinModule.irreducible _ _ u dim M (fun x => m (U x))

end LieCharTwo.NormalAction
