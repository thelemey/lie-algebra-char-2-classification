import LieCharTwo.PlaneRows

namespace LieCharTwo.PlaneEven

open Module FanoDirections PencilLabels PencilTwist PencilSwitch PencilTable SpecialSizes SpecialIdeal PlaneSection PlaneRows

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} {t : L}

variable {N : ∀ j, End k (W j)} {d : I → I → k} (p : SpecialForms.Data G i N d t)
  (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3)

omit [FiniteDimensional k L] [CharP k 2] in
include s in
theorem component {V : I → Submodule k L} (sub : ∀ j, V j ≤ W j) (P : I → Prop)
    {x : L} (hx : x ∈ W j) (u : x ∈ piece V P) : x ∈ V j := by
  let := DirectSum.IsInternal.chooseDecomposition W s
  suffices (↑(DirectSum.decompose W x j) : L) ∈ V j by rwa [DirectSum.decompose_of_mem_same W hx] at this
  refine Submodule.iSup_induction (fun r : {r // P r} => V r.val)
    (motive := fun y => (↑(DirectSum.decompose W y j) : L) ∈ V j) u ?_ ?_ ?_
  · rintro ⟨r,_⟩ y hy
    change y ∈ V r at hy
    by_cases e : r = j
    · subst r
      rwa [DirectSum.decompose_of_mem_same W (sub j hy)]
    rw [DirectSum.decompose_of_mem_ne W (sub r hy) e]
    exact Submodule.zero_mem _
  · simp
  intro y z a b
  rw [DirectSum.decompose_add]
  exact (V j).add_mem a b

omit [FiniteDimensional k L] [CharP k 2] in
include p s in
theorem ker (nj : j ≠ 0) (a : G.χ j t = 0) (x : W j) :
    (x : L) ∈ SpecialIdeal.radical G N t ↔ x ∈ LinearMap.ker (N j) := by
  constructor
  · intro hx
    have g := component s (sub G p) _ x.property hx
    rw [part,ite_eq_right nj] at g
    obtain ⟨y,hy,r⟩ := g
    exact (show y = x from Subtype.ext r) ▸ hy
  intro hx
  apply inside G a
  rw [part,ite_eq_right nj]
  exact ⟨x,hx,rfl⟩

omit [FiniteDimensional k L] in
include p in
theorem pair : ∃ j l, Pair j l ∧ G.χ j t = 0 ∧ G.χ l t = 0 := by
  obtain ⟨a,ia⟩ := PencilLocal.other i p.chart.hi
  have adjust (v : I) (iv : Pair i v) : ∃ j, Pair i j ∧ G.χ j t = 0 ∧ (j = v ∨ j = i+v) := by
    rcases values G p.torus v with e|e
    · exact ⟨v,iv,e,.inl rfl⟩
    exact ⟨i+v,PencilTwist.flip (plus iv),by rw [G.add _ p.torus.1,p.torus.2.1,e,PencilElimination.twice (k := k)],.inr rfl⟩
  obtain ⟨j,ij,A,_⟩ := adjust a ia
  obtain ⟨b,g⟩ := PencilPropagation.basis _ _ ij
  obtain ⟨l,il,B,rfl|rfl⟩ := adjust b ⟨g.1,g.2.2.1,g.2.2.2.2.2.1⟩
  · exact ⟨j,l,⟨ij.2.1,il.2.1,g.2.2.2.2.1⟩,A,B⟩
  refine ⟨j,i+b,⟨ij.2.1,il.2.1,?_⟩,A,B⟩
  intro e
  exact g.2.2.2.2.2.2 (by rw [e,← add_assoc,PencilSwitch.cancel,zero_add])

include p s h in
theorem plane : Nonempty (PlaneModel.Plane k ((central k t) ⧸ ideal G p s)) := by
  obtain ⟨f,m,eq⟩ := PlaneQuotient.project (ideal G p s) (fun _ => line_mem G p)
  have all (j l : I) (jl : Pair j l) (a : G.χ j t = 0) (b : G.χ l t = 0) : Row G f j l := by
    have e (x : W j) : f x = 0 ↔ x ∈ LinearMap.ker (N j) :=
      (eq _ (PlaneRows.weight G p.torus.1 a x.property)).trans (ker G p s jl.1 a x)
    refine ⟨?_,fun x => by rw [SpecialForms.radical G p jl a b,e]⟩
    by_contra! r
    have top : LinearMap.ker (N j) = ⊤ := top_unique (fun x _ => (e x).mp (r x))
    have v := (SpecialForms.ranks G p jl a b).2
    rw [top,finrank_top,G.dim _ jl.1] at v
    omega
  obtain ⟨j,l,jl,a,b⟩ := pair G p
  have u : Axis G i j l t := ⟨SpecialForms.free G p jl a b,p.torus.1,p.torus.2.1,a,b⟩
  exact PlaneRows.plane G f s h u m (all _ _ jl a b) (all _ _ (PencilTwist.flip jl) b a)
    (all _ _ (plus jl) (by rw [G.add _ p.torus.1,a,b,zero_add]) a)

end LieCharTwo.PlaneEven
