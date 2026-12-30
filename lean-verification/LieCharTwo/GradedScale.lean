import LieCharTwo.GradedOuter

namespace LieCharTwo.GradedScale

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm GradedLabels GradedWedge GradedAlt SymplecticFour SymplecticSix GradedRep GradedAction GradedEven GradedOuter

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

variable (f : SymplecticFour.Frame (B G p q j)) {D : End k (range (N i))}
  (hd : D ∈ operators (B G p q j)) (hy : Rep G p q j D y)

variable (l : J G t)

include d₀ in
theorem normalize : Label G p q l ((G.χ l.val w)⁻¹ • w) := by
  refine ⟨(W 0).smul_mem _ d₀.tor,by rw [map_smul,d₀.zero,smul_zero],
    by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (d₀.nz l)],?_,?_⟩
  · intro j
    rw [map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (d₀.nz l)) (d₀.nz j)
  intro m u v
  rw [d₀.scale m,d₀.scale l,map_smul,smul_eq_mul,mul_comm (G.χ l.val w)⁻¹,
    mul_assoc,← mul_assoc (G.χ l.val w)⁻¹,inv_mul_cancel₀ (d₀.nz l),one_mul]

include d₀ in
theorem space : operators (B G p q l) = operators β := by
  ext A
  change (∀ u, B G p q l (A u) u = 0) ↔ ∀ u, β (A u) u = 0
  simp only [d₀.scale l,mul_eq_zero,or_iff_right (d₀.nz l)]

include d₀ in
theorem exterior : phi (B G p q l) u v = G.χ l.val w • phi β u v := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply,SymplecticFour.apply,SymplecticFour.apply,d₀.scale l,d₀.scale l,
    smul_add,smul_smul,smul_smul]

include d₀ in
theorem frame : ∃ g : Frame (B G p q l), tau (B G p q l) g = tau β f := by
  let c := (G.χ l.val w)⁻¹
  have t (u v : E) : B G p q l u (c • v) = β u v := by
    rw [map_smul,smul_eq_mul,d₀.scale l,← mul_assoc,inv_mul_cancel₀ (d₀.nz l),one_mul]
  refine ⟨⟨f.x,c • f.y,f.z,c • f.w,(t _ _).trans f.xy,(t _ _).trans f.zw,?_,(t _ _).trans f.xw,?_,?_⟩,?_⟩
  · rw [d₀.scale l,f.xz,mul_zero]
  · rw [map_smul,LinearMap.smul_apply,d₀.scale l,f.yz,mul_zero,smul_zero]
  · rw [t,map_smul,LinearMap.smul_apply,f.yw,smul_zero]
  apply LinearMap.ext
  intro A
  change B G p q l (A f.x) (c • f.y) + B G p q l (A f.z) (c • f.w) = β (A f.x) f.y + β (A f.z) f.w
  rw [t,t]

omit [CharP k 2] [FiniteDimensional k L] in
theorem ratio (a : I) (c : k) : G.χ a ((G.χ l.val w)⁻¹ • w) * c = (G.χ a w / G.χ l.val w) * c := by
  rw [map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm (G.χ l.val w)⁻¹]

include h ha d₀ in
theorem mixed : Rep G p q l (G.χ l.val w • phi β u v + (G.χ a w * β u v) • (1 : End k E))
    (cross G p q l a u v) := by
  have t := GradedAction.mixed G p h q l ha u v (normalize G p q j d₀ l)
  rw [exterior G p q j u v d₀ l,d₀.scale l,ratio,← mul_assoc,div_mul_cancel₀ _ (d₀.nz l)] at t
  exact t

variable (hl : Rep G p q l D y)

include h ha d₀ hd hl in
theorem oddActions : ⁅y,Z G p q a u⁆ = Z G p q (l.val+a) (D u + (G.χ a w / G.χ l.val w * tau β f D) • u) ∧
    ⁅y,V G p q a u⁆ - V G p q (l.val+a) (D u + (G.χ (l.val+a) w / G.χ l.val w * tau β f D) • u) ∈ M₁ := by
  obtain ⟨g,e⟩ := frame G p q j d₀ f l
  have d : D ∈ operators (B G p q l) := by rw [space G p q j d₀ l]; exact hd
  have s := normalize G p q j d₀ l
  have a := GradedAction.positive G p h q l ha s g d hl u
  have b := GradedAction.negative G p h q l ha s g d hl u
  rw [e,ratio] at a b
  exact ⟨a,b⟩

include h d₀ hd hl in
theorem outer (m n : J G t) (r : n.val = m.val+l.val) :
    ⁅high G p q m,y⁆ = (G.χ n.val w / G.χ l.val w * tau β f D) • high G p q n ∧
    ⁅y,low G p q m⁆ - (G.χ n.val w / G.χ l.val w * tau β f D) • low G p q n ∈ Y₀ := by
  obtain ⟨g,e⟩ := frame G p q j d₀ f l
  have d : D ∈ operators (B G p q l) := by rw [space G p q j d₀ l]; exact hd
  have s := normalize G p q j d₀ l
  have a := edge G p h q l s g d hl m n r
  have b := GradedOuter.lower G p h q l s g d hl m n r
  rw [e,ratio] at a b
  exact ⟨a,b⟩

variable {F : End k (range (N i))} (hf : F ∈ operators (B G p q j))

include h d₀ hd hl hf in
theorem distinct (m n : J G t) (hm : Rep G p q m F x) (r : n.val = l.val+m.val) : Rep G p q n
    (matrix D F (G.χ m.val w / G.χ l.val w * tau β f D) (G.χ l.val w / G.χ m.val w * tau β f F)) ⁅y,x⁆ := by
  obtain ⟨g,e⟩ := frame G p q j d₀ f l
  obtain ⟨g',e'⟩ := frame G p q j d₀ f m
  have d : D ∈ operators (B G p q l) := by rw [space G p q j d₀ l]; exact hd
  have c : F ∈ operators (B G p q m) := by rw [space G p q j d₀ m]; exact hf
  have a := GradedEven.distinct G p h q l (normalize G p q j d₀ l) g d hl m n (normalize G p q j d₀ m) g' c hm r
  rwa [e,e',ratio,ratio] at a

include h d₀ hd hl hf in
theorem same (hx : Rep G p q l F x) : ∃ c : k, ⁅y,x⁆ = c • t ∧ matrix D F (tau β f D) (tau β f F) = c • (1 : End k E) := by
  obtain ⟨g,e⟩ := frame G p q j d₀ f l
  have d : D ∈ operators (B G p q l) := by rw [space G p q j d₀ l]; exact hd
  have c : F ∈ operators (B G p q l) := by rw [space G p q j d₀ l]; exact hf
  have a := GradedEven.same G p h q l (normalize G p q j d₀ l) g d hl c hx
  rwa [e] at a

end LieCharTwo.GradedScale
