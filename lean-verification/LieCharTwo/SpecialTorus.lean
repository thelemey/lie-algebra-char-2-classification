import LieCharTwo.CentralLocal

namespace LieCharTwo.SpecialTorus

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilPropagation PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I}

/-- The data needed to identify the even plane, without any genericity condition. -/
structure Chart (G : Grading W) (i : I) (N : ∀ j, End k (W j)) (d : I → I → k) : Prop where
  hi : i ≠ 0
  nd : ∀ j, Pair i j → (form W G.χ j i).Nondegenerate
  row : ∀ j l, PencilLabels.Free i j l → ∀ x : W j, N j x = 0 → ∀ y : W j,
    form W G.χ j l x y = d j l * form W G.χ j i x y
  cross : ∀ j l, PencilLabels.Free i j l → (d j l = 0 ↔ d l j = 0) ∧ (d j l = 1 → d l j ≠ 1)
  ranks : ∀ j l, PencilLabels.Free i j l →
    let r := fun j => finrank k (LinearMap.range (N j))
    (r j = 2 ∧ r (i+j) = 4 ∧ (d j l = 0 ∨ d j l = 1) ∧ d (i+j) l ≠ 0 ∧ d (i+j) l ≠ 1) ∨
    (r (i+j) = 2 ∧ r j = 4 ∧ (d (i+j) l = 0 ∨ d (i+j) l = 1) ∧ d j l ≠ 0 ∧ d j l ≠ 1)

variable {N : ∀ j, End k (W j)} {d : I → I → k} (p : Chart G i N d)
local notation "R" => (fun j => finrank k (LinearMap.range (N j)))

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem bit (g : PencilLabels.Free i j l) : R j = 2 ↔ d j l = 0 ∨ d j l = 1 := by
  have t := p.ranks j l g
  dsimp only at t ⊢
  grind

omit [CharP k 2] in
include p in
theorem witness (ij : Pair i j) (r : R j = 2) : ∃ t ∈ W 0, G.χ i t = 1 ∧ G.χ j t = 0 ∧
    ∀ l, PencilLabels.Free i j l → G.χ l t = d j l := by
  have e := (N j).finrank_range_add_finrank_ker
  dsimp only at r
  rw [G.dim j ij.2.1,r] at e
  let : Nontrivial (LinearMap.ker (N j)) := finrank_pos_iff.mp (by omega : 0 < finrank k (LinearMap.ker (N j)))
  obtain ⟨x,nx⟩ := exists_ne (0 : LinearMap.ker (N j))
  obtain ⟨y,hy⟩ := CentralWitness.dual _ (p.nd j ij) x.val (fun a => nx (Subtype.ext a))
  exact ⟨_,same G x.val.property y.property,hy,diag G x.val.property y.property,
    fun l g => (p.row j l g x.val x.property y).trans (by rw [hy,mul_one])⟩

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem classify (g : PencilLabels.Free i j l) (r : R j = 2) : R l = 2 ↔ d j l = 0 := by
  have t := (bit G p g).mp r
  rw [bit G p (permute _ _ _ g).1]
  obtain ⟨eq,ne⟩ := p.cross j l g
  grind

def Torus (i : I) (N : ∀ j, End k (W j)) (t : L) :=
  t ∈ W 0 ∧ G.χ i t = 1 ∧ G.sqr t = t ∧
  ∀ j, Pair i j → (G.χ j t = 0 ∧ finrank k (LinearMap.range (N j)) = 2) ∨
    (G.χ j t = 1 ∧ finrank k (LinearMap.range (N j)) = 4)

include p in
theorem make (ij : Pair i j) (r : R j = 2) {t : L} (ht : t ∈ W 0) (a : G.χ i t = 1)
    (b : G.χ j t = 0) (eval : ∀ l, PencilLabels.Free i j l → G.χ l t = d j l) : Torus G i N t := by
  obtain ⟨l,g⟩ := basis _ _ ij
  refine ⟨ht,a,?_,?_⟩
  · apply CentralLocal.sep G g (G.tor _ _ ht) ht
    · rw [tor_square G ht ij.1,a,one_pow]
    · rw [tor_square G ht ij.2.1,b,zero_pow (by decide : 2 ≠ 0)]
    rw [tor_square G ht g.2.2.1,eval _ g]
    rcases (bit G p g).mp r with z|z <;> simp [z]
  intro u iu
  by_cases h : j = u
  · subst u
    exact .inl ⟨b,r⟩
  by_cases e : i+j = u
  · subst u
    have q := p.ranks j l g
    rw [G.add _ ht,a,b,add_zero]
    dsimp only at r q
    grind
  have f : PencilLabels.Free i j u := ⟨ij.1,ij.2.1,iu.2.1,ij.2.2,h,iu.2.2,e⟩
  have t' := classify G p f r
  have alt := (bit G p f).mp r
  have low := p.ranks u j (permute _ _ _ f).1
  rw [eval _ f]
  dsimp only at low t'
  grind

omit [FiniteDimensional k L] in
theorem unique {t u : L} (ht : Torus G i N t) (hu : Torus G i N u) : t = u := by
  apply sub_eq_zero.mp
  apply G.sep _ ((W 0).sub_mem ht.1 hu.1)
  intro j
  rw [map_sub,sub_eq_zero]
  by_cases a : j = 0
  · subst j
    have x := G.add _ ht.1 0 0
    have y := G.add _ hu.1 0 0
    rw [zero_add,twice (k := k)] at x y
    exact x.trans y.symm
  by_cases b : i = j
  · rw [← b,ht.2.1,hu.2.1]
  have hi : i ≠ 0 := by
    rintro rfl
    have e := G.add _ ht.1 0 0
    rw [zero_add,twice (k := k),ht.2.1] at e
    exact one_ne_zero e
  have x := ht.2.2.2 j ⟨hi,a,b⟩
  have y := hu.2.2.2 j ⟨hi,a,b⟩
  grind

include p in
theorem exists_unique : ∃! t, Torus G i N t := by
  obtain ⟨j,ij⟩ := PencilLocal.other _ p.hi
  obtain ⟨l,g⟩ := basis _ _ ij
  obtain ⟨u,iu,r⟩ : ∃ u, Pair i u ∧ R u = 2 := by
    rcases p.ranks j l g with a|a
    · exact ⟨j,ij,a.1⟩
    exact ⟨i+j,PencilTwist.flip (plus ij),a.1⟩
  obtain ⟨t,ht,a,b,e⟩ := witness G p iu r
  have q := make G p iu r ht a b e
  exact ⟨t,q,fun _ h => unique G h q⟩

include p in
theorem coord {t : L} (ht : Torus G i N t) (g : PencilLabels.Free i j l) (r : R j = 2) : G.χ l t = d j l := by
  have ij : Pair i j := ⟨g.1,g.2.1,g.2.2.2.1⟩
  obtain ⟨u,hu,a,b,e⟩ := witness G p ij r
  rw [unique G ht (make G p ij r hu a b e),e _ g]

end LieCharTwo.SpecialTorus
