import LieCharTwo.OddTransport

namespace LieCharTwo.OddAtlas

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

structure Atlas (p : Layers G i N d t r) (X : ∀ j : J G t, W j.val) where
  o : J G t
  c : J G t → k
  nz : ∀ j, c j ≠ 0
  base : c o = 1
  T : I → End k M₁
  invol : ∀ a, T a * T a = 1
  wt : ∀ a, G.χ a t = 0 → ∀ z : M₁, (z : L) ∈ W i → (T a z : L) ∈ W (a+i)
  trans : ∀ j : J G t, ∀ a, G.χ a t = 0 → (c j • D G p X j o) * T a = T (j.val+o.val+a)

include p h in
theorem exists_atlas [IsAlgClosed k] : Nonempty (Atlas G p X) := by
  obtain ⟨v,w,n⟩ := OddTransport.pair G p
  have l := line (show Pair v.val w.val from ⟨v.property.1,w.property.1,n⟩) rfl
  let o : J G t := ⟨v.val+w.val,l.1.2.1,by rw [G.add _ p.data.torus.1,v.property.2,w.property.2,zero_add]⟩
  obtain ⟨c,nz,b,sq,comm⟩ := OddMoves.normalize G p h o
  let E := fun j => c j • D G p X j o
  let T := OddTransport.move v.val w.val (E w) (E v)
  have z : T 0 = 1 := by simp [T,OddTransport.move]
  have a : ∀ (j : J G t) a, G.χ a t = 0 → E j * T a = T (j.val+o.val+a) := by
    intro j a ha
    obtain ⟨x,y⟩ := OddTransport.shift G p v w n (E w) (E v) (sq w) (sq v) (comm w v) ha
    rcases cover G p v w n j.property.2 with g|g|g|g
    · exact (j.property.1 g).elim
    · have e : j = v := Subtype.ext g
      rw [e,show v.val+o.val = w.val from l.2.2.2.2]; exact y
    · have e : j = w := Subtype.ext g
      rw [e,show w.val+o.val = v.val from l.2.2.1]; exact x
    have e : j = o := Subtype.ext g
    rw [e,PencilSwitch.cancel,zero_add,show E o = 1 by unfold E; rw [b,one_smul,OddMoves.diag G p h],one_mul]
  refine ⟨o,c,nz,b,T,OddTransport.invol (E w) (E v) (sq w) (sq v) (comm w v) _ _,?_,a⟩
  have step (j : J G t) (u : I) (hu : G.χ u t = 0) (m : M₁) (hm : (T u m : L) ∈ W (u+i)) :
      (T (j.val+o.val+u) m : L) ∈ W (j.val+o.val+u+i) := by
    rw [← a j u hu,add_assoc (j.val+o.val)]
    change (c j • D G p X j o (T u m) : M₁).val ∈ _
    rw [Submodule.coe_smul_of_tower,OddMoves.formula]
    exact Submodule.smul_mem _ _ (G.close _ _ _ (G.close _ _ _ (r j.val).property _ (X o).property) _ hm)
  intro j hj m hm
  have t0 : (T 0 m : L) ∈ W (0+i) := by rw [z,zero_add]; exact hm
  have u := step w 0 (SpecialSizes.zero G p.data.torus) m t0
  have e := step v 0 (SpecialSizes.zero G p.data.torus) m t0
  rw [show w.val+o.val = v.val from l.2.2.1,add_zero] at u
  rw [show v.val+o.val = w.val from l.2.2.2.2,add_zero] at e
  rcases cover G p v w n hj with rfl|rfl|rfl|rfl
  · exact t0
  · exact u
  · exact e
  have q := step w w.val w.property.2 m e
  rwa [show w.val+o.val = v.val from l.2.2.1] at q

variable (q : Atlas G p X)

noncomputable def embed (p : Layers G i N d t r) : range (N i) →ₗ[k] M₁ :=
  ((W i).subtype.comp (range (N i)).subtype).codRestrict M₁
    (fun z => inside (p.data.torus.2.1.trans_ne one_ne_zero) z.val z.property)

noncomputable def Z (a : I) := (M₁).subtype.comp ((q.T (a+i)).comp (embed G p))

include q in
theorem inj (a : I) : Function.Injective (Z G p q a) := by
  intro u v e
  have t : q.T (a+i) (embed G p u) = q.T (a+i) (embed G p v) := Subtype.ext e
  have g := congrArg (q.T (a+i)) t
  change (q.T (a+i)*q.T (a+i)) (embed G p u) = (q.T (a+i)*q.T (a+i)) (embed G p v) at g
  rw [q.invol] at g
  have e := congrArg Subtype.val g
  exact Subtype.ext (Subtype.ext e)

include q in
theorem wt (ha : G.χ a t = 1) (u : range (N i)) : Z G p q a u ∈ W a := by
  have h : G.χ (a+i) t = 0 := by rw [G.add _ p.data.torus.1,ha,p.data.torus.2.1,PencilElimination.twice (k := k)]
  have t := q.wt _ h (embed G p u) u.val.property
  rwa [add_assoc,PencilSwitch.cancel,add_zero] at t

include q in
theorem mem (a : I) (u : range (N i)) : Z G p q a u ∈ M₁ := (q.T (a+i) (embed G p u)).property

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem inter (ha : G.χ a t = 1) : M₁ ⊓ W a = (range (N a)).map (W a).subtype := by
  apply le_antisymm
  · intro x hx
    exact ⟨proj p.internal a x,(member p.internal hx.1 a).1,WeightBlocks.self p.internal hx.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨inside (ha.trans_ne one_ne_zero) z hz,z.property⟩

include q in
theorem onto (ha : G.χ a t = 1) : range (Z G p q a) = M₁ ⊓ W a := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z,rfl⟩
    exact ⟨mem G p q a z,wt G p q ha z⟩
  rw [finrank_range_of_inj (inj G p q a),inter G p ha,
    ← (Submodule.equivMapOfInjective (W a).subtype (W a).subtype_injective (range (N a))).finrank_eq,
    p.rank,(image G p.data p.rank ha).1]

end LieCharTwo.OddAtlas
