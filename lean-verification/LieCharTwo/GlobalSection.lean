import LieCharTwo.SectionProjection
import LieCharTwo.OddLayers
import LieCharTwo.AxisCriterion

namespace LieCharTwo.GlobalSection

open Module LinearMap FanoDirections PencilSwitch OddLayers

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}

structure Local (T : Frame k L n) (i : Index n) (r : Index n → k)
    (U : I →+ Index n) (Q : Type*) [LieRing Q] [LieAlgebra k Q] [FiniteDimensional k Q] where
  inj : Function.Injective U
  axis : U a = i
  alg : LieSubalgebra k L
  f : L →ₗ[k] Q
  onto : ∀ q, ∃ x ∈ alg, f x = q
  eq : ∀ {x y : L}, x ∈ alg → y ∈ alg → f x = f y → x = y
  lie : ∀ x ∈ alg, ∀ y ∈ alg, f ⁅x,y⁆ = ⁅f x,f y⁆
  sub : ∀ j, T.X (U j) ≤ alg.toSubmodule
  W : I → Submodule k Q
  G : Grading W
  N : ∀ j, End k (W j)
  label : I → I → k
  t : Q
  s : ∀ j, W j
  layers : Layers G a N label t s
  pencil : ∀ j, j ≠ 0 → AxisCriterion.Pencil G (N j)
  wt : ∀ j, W j = (T.X (U j)).map f
  parity : ∀ j, G.χ j t = r (U j)

def Cover (T : Frame k L n) (i : Index n) (r : Index n → k) :=
  ∀ j l : Index n, ∃ (U : I →+ Index n) (x y : I) (B : LieSubalgebra k L) (Z : LieIdeal k B),
    U x = j ∧ U y = l ∧ Nonempty (Local T i r U (B ⧸ Z))

variable {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j : I}

theorem mem {x : L} (m : x ∈ T.X (U j)) : d.f x ∈ d.W j := by
  rw [d.wt]; exact ⟨x,m,rfl⟩

theorem lift {y : Q} (m : y ∈ d.W j) : ∃ x ∈ T.X (U j), d.f x = y := by
  rw [d.wt] at m; exact m

theorem zero {x : L} (m : x ∈ d.alg) (e : d.f x = 0) : x = 0 :=
  d.eq m d.alg.zero_mem (e.trans (map_zero _).symm)

theorem reflect {V : Submodule k L} (h : V ≤ d.alg.toSubmodule) {x : L} (m : x ∈ d.alg) :
    d.f x ∈ V.map d.f ↔ x ∈ V := by
  constructor
  · rintro ⟨y,l,w⟩; exact d.eq (h l) m w ▸ l
  exact fun l => ⟨_,l,rfl⟩

theorem rank {V : Submodule k L} (h : V ≤ d.alg.toSubmodule) :
    finrank k (V.map d.f) = finrank k V := by
  have z : ker (d.f.comp V.subtype) = ⊥ := by
    apply ker_eq_bot.mpr
    exact fun x y e => Subtype.ext (d.eq (h x.property) (h y.property) e)
  have e := SectionProjection.image_rank V d.f
  rwa [z,finrank_bot,add_zero] at e

end LieCharTwo.GlobalSection
