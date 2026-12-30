import LieCharTwo.WeightBlocks
import LieCharTwo.OddBrackets

namespace LieCharTwo.OddLayers

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

open scoped Classical

structure Layers (G : Grading W) (i : I) (N : ∀ j, End k (W j)) (d : I → I → k) (t : L) (r : ∀ j, W j) : Prop where
  data : Data G i N d t
  internal : DirectSum.IsInternal W
  tor : finrank k (W 0) = 3
  rank : finrank k (range (N i)) = 4
  rule : Compatible G N
  zero : r 0 = 0
  mark : ∀ j, j ≠ 0 → G.χ j t = 0 → ∃ x y, OddLine.Mark G i j N t x y ∧ r j = N j x

noncomputable def M (N : ∀ j, End k (W j)) (t : L) := block (fun j => range (N j)) (fun j => G.χ j t ≠ 0)
noncomputable def Y (i : I) (t : L) (r : ∀ j, W j) := block (fun j => OddStabilizer.Y G i (r j)) (fun j => G.χ j t = 0)
noncomputable def U (t : L) (r : ∀ j, W j) := block (fun j => k ∙ r j) (fun j => G.χ j t = 0)

variable (p : Layers G i N d t r)

omit [FiniteDimensional k L] in
include p in
theorem val (h : G.χ a t ≠ 0) : G.χ a t = 1 := (values G p.data.torus _).resolve_left h

include p in
theorem sizes : finrank k (M G N t) = 16 ∧ finrank k (Y G i t r) = 24 ∧ finrank k (U G t r) = 3 := by
  obtain ⟨ce,co⟩ := count G p.data.torus
  have m (a : {j // G.χ j t ≠ 0}) : finrank k (range (N a.val)) = 4 :=
    (image G p.data p.rank (val G p a.property)).1
  refine ⟨?_,?_⟩
  · rw [M,WeightBlocks.dim p.internal,Finset.sum_congr rfl (g := fun _ => 4) (fun j _ => m j),
      Finset.sum_const,Finset.card_univ,co]; decide
  let z : {j // G.χ j t = 0} := ⟨0,SpecialSizes.zero G p.data.torus⟩
  have my : finrank k (OddStabilizer.Y G i (r z.val)) = 3 := by
    change finrank k (OddStabilizer.Y G i (r 0)) = 3
    rw [p.zero,OddStabilizer.Y,map_zero,ker_zero,finrank_top,p.tor]
  have mu : finrank k (k ∙ r z.val) = 0 := by
    change finrank k (k ∙ r 0) = 0
    simp [p.zero]
  have g (a : {j // G.χ j t = 0}) (h : a ∈ Finset.univ.erase z) :
      finrank k (OddStabilizer.Y G i (r a.val)) = 7 ∧ finrank k (k ∙ r a.val) = 1 := by
    obtain ⟨x,y,b,e⟩ := p.mark _ (fun u => (Finset.mem_erase.mp h).1 (Subtype.ext u)) a.property
    rw [e]
    exact ⟨OddStabilizer.dim G b,finrank_span_singleton (OddLine.nonzero G b)⟩
  constructor
  · rw [Y,WeightBlocks.dim p.internal,← Finset.add_sum_erase _ _ (Finset.mem_univ z),my,
      Finset.sum_congr rfl (g := fun _ => 7) (fun j hj => (g j hj).1),Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,ce]; decide
  rw [U,WeightBlocks.dim p.internal,← Finset.add_sum_erase _ _ (Finset.mem_univ z),mu,
    Finset.sum_congr rfl (g := fun _ => 1) (fun j hj => (g j hj).2),Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,ce]; decide

include p in
theorem sub : U G t r ≤ Y G i t r ∧ Y G i t r ≤ eig t (0 : k) ∧ M G N t ≤ eig t (1 : k) := by
  obtain ⟨e,o,_⟩ := identify G p.internal p.data.torus
  rw [e,o,← WeightBlocks.full,← WeightBlocks.full W (fun j => G.χ j t ≠ 0)]
  refine ⟨WeightBlocks.all ?_,WeightBlocks.all ?_,WeightBlocks.all ?_⟩
  · intro j h v hv
    apply inside (A := fun j => OddStabilizer.Y G i (r j)) h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply Submodule.smul_mem
    apply mem_ker.mpr
    change G.χ i ⁅(r j : L),(r j : L)⁆ = 0
    rw [lie_self,map_zero]
  · exact fun _ h v _ => inside h v (Submodule.mem_top : v ∈ (⊤ : Submodule k _))
  exact fun _ h v _ => inside h v (Submodule.mem_top : v ∈ (⊤ : Submodule k _))

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem diagonal (v : W 0) : v ∈ OddStabilizer.Y G i (r 0) := by
  rw [p.zero,OddStabilizer.Y,map_zero,ker_zero]
  trivial

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem even_mem {v : L} (h : v ∈ Y G i t r) (j : I) : proj p.internal j v ∈ OddStabilizer.Y G i (r j) :=
  (member p.internal h j).1

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem odd_mem {v : L} (h : v ∈ M G N t) (j : I) : proj p.internal j v ∈ range (N j) :=
  (member p.internal h j).1

omit [CharP k 2] [FiniteDimensional k L] in
theorem make (a : Data G i N d t) (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3)
    (rk : finrank k (range (N i)) = 4) (u : Compatible G N)
    (marks : ∀ j, j ≠ 0 → G.χ j t = 0 → ∃ x y, OddLine.Mark G i j N t x y) :
    ∃ r, Layers G i N d t r := by
  have choose (j : I) : ∃ v : W j, (j = 0 → v = 0) ∧
      (j ≠ 0 → G.χ j t = 0 → ∃ x y, OddLine.Mark G i j N t x y ∧ v = N j x) := by
    by_cases q : j ≠ 0 ∧ G.χ j t = 0
    · obtain ⟨x,y,m⟩ := marks _ q.1 q.2
      exact ⟨N j x,fun e => (q.1 e).elim,fun _ _ => ⟨x,y,m,rfl⟩⟩
    exact ⟨0,fun _ => rfl,fun n e => (q ⟨n,e⟩).elim⟩
  choose r hr using choose
  exact ⟨r,a,s,h,rk,u,(hr 0).1 rfl,fun j => (hr j).2⟩

theorem construct [IsAlgClosed k] (a : Data G i N d t)
    (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3)
    (rk : finrank k (range (N i)) = 4) (u : Compatible G N) :
    ∃ r, Layers G i N d t r :=
  make G a s h rk u (fun _ nj hj => OddLine.mark G a rk nj hj u)

end LieCharTwo.OddLayers
