import LieCharTwo.GradedDerived

namespace LieCharTwo.GradedTable

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix GradedRep GradedAction GradedEven GradedOuter GradedScale GradedDerived

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

variable (q : Atlas G p X) (j : J G t) (ha : G.χ a t = 1)

local notation "E" => range (N i)
variable (u v : range (N i))

local notation "β" => B G p q j
variable {w : L} (d₀ : Label G p q j w)

variable (f : SymplecticFour.Frame (B G p q j))

local notation "R" => GradedRep.Rep G p q
local notation "τ" => SymplecticFour.tau β f
local notation "s₁" => high G p q
local notation "x₁" => low G p q
local notation "Z₁" => Z G p q
local notation "V₁" => V G p q

/-- Equalities in the graded table, expressed on representatives of the filtration. -/
structure Table (w : L) : Prop where
  label : Label G p q j w
  nd : (β).Nondegenerate
  alt : (β).IsAlt
  dim : finrank k (operators β) = 6
  onto : ∀ l, ∀ D ∈ operators β, ∃ y, R l D y
  full : ∀ l : J G t, ∀ y ∈ Y₀, y ∈ W l.val → ∃! D : End k E, D ∈ operators β ∧ R l D y
  at_zero : ∀ a, G.χ a t = 1 → ∀ u v, ⁅V₁ a u,Z₁ a v⁆ = β u v • (w + G.χ a w • t)
  pairs : ∀ a, G.χ a t = 1 → ∀ l : J G t, ∀ u v,
    ⁅Z₁ (l.val+a) u,Z₁ a v⁆ = (G.χ l.val w * β u v) • s₁ l ∧
    ⁅V₁ a u,V₁ (l.val+a) v⁆ - (G.χ l.val w * β u v) • x₁ l ∈ Y₀ ∧
    R l (G.χ l.val w • phi β u v + (G.χ a w * β u v) • (1 : End k E)) ⁅V₁ a u,Z₁ (l.val+a) v⁆
  odd : ∀ l : J G t, ∀ D ∈ operators β, ∀ y, R l D y → ∀ a, G.χ a t = 1 → ∀ u,
    ⁅y,Z₁ a u⁆ = Z₁ (l.val+a) (D u + (G.χ a w / G.χ l.val w * τ D) • u) ∧
    ⁅y,V₁ a u⁆ - V₁ (l.val+a) (D u + (G.χ (l.val+a) w / G.χ l.val w * τ D) • u) ∈ M₁
  outer : ∀ l m n : J G t, n.val = m.val+l.val → R n 1 ⁅s₁ m,x₁ l⁆ ∧
    ∀ D ∈ operators β, ∀ y, R l D y → ⁅s₁ m,y⁆ = (G.χ n.val w / G.χ l.val w * τ D) • s₁ n ∧
      ⁅y,x₁ m⁆ - (G.χ n.val w / G.χ l.val w * τ D) • x₁ n ∈ Y₀
  equal : ∀ l : J G t, ∀ D ∈ operators β, ∀ y, R l D y → ⁅s₁ l,y⁆ = 0 ∧ ⁅y,x₁ l⁆ ∈ Y₀ ∧
    ∀ F ∈ operators β, ∀ x, R l F x → ∃ c : k, ⁅y,x⁆ = c • t ∧ matrix D F (τ D) (τ F) = c • (1 : End k E)
  bracket : ∀ l m n : J G t, n.val = l.val+m.val → ∀ D ∈ operators β, ∀ y, R l D y →
    ∀ F ∈ operators β, ∀ x, R m F x → R n (matrix D F (G.χ m.val w / G.χ l.val w * τ D)
      (G.χ l.val w / G.χ m.val w * τ F)) ⁅y,x⁆
  derived : degreeZero G i N t r ⊓ W 0 = (k ∙ t ⊔ k ∙ w : Submodule k L)
  proper : ¬ W 0 ≤ degreeZero G i N t r

include h d₀ in
theorem table : Table G p q j f w := by
  have nd := GradedForm.nondeg G p h q j
  refine ⟨d₀,nd,alternating G p h q j,SymplecticSix.size β nd p.rank,?_,?_,
    fun _ ha u v => GradedLabels.diagonal G p q j ha u v d₀,?_,
    fun l _ d _ hy _ ha u => oddActions G p h q j ha u d₀ f d l hy,
    fun l m n e => ⟨GradedOuter.identity G p h q m l n e,fun _ d _ hy => GradedScale.outer G p h q j d₀ f d l hy m n e⟩,
    fun l _ d _ hy => ⟨(testY G p q l hy.wt).mp hy.inside,coincident G p q l hy,
      fun _ c _ hx => GradedScale.same G p h q j d₀ f d l hy c hx⟩,
    fun l m n e _ d _ hy _ c _ hx => GradedScale.distinct G p h q j d₀ f d l hy c m n hx e,
    toral G p h q j d₀,GradedDerived.proper G p h q j d₀⟩
  · intro l D d
    obtain ⟨g,_⟩ := GradedScale.frame G p q j d₀ f l
    rw [← space G p q j d₀ l] at d
    obtain ⟨y,a,_⟩ := realize G p h q l (normalize G p q j d₀ l) g d
    exact ⟨y,a⟩
  · intro l y hy hw
    rw [← space G p q j d₀ l]
    exact GradedRep.complete G p h q l hy hw
  intro a ha l u v
  exact ⟨by rw [GradedForm.positive G p q l ha,d₀.scale],by rw [← d₀.scale]; exact GradedForm.negative G p h q l ha u v,
    GradedScale.mixed G p h q j ha u v d₀ l⟩

include h in
theorem exists_table : ∃ f : Frame β, ∃ w, Table G p q j f w := by
  obtain ⟨w,z⟩ := GradedLabels.label G p h q j
  obtain ⟨f⟩ := SymplecticFour.make β (GradedForm.nondeg G p h q j) (alternating G p h q j) (GradedForm.sym G p q j) p.rank
  exact ⟨f,w,table G p h q j z f⟩

end LieCharTwo.GradedTable
