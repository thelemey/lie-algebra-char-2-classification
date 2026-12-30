import LieCharTwo.OddGlobal

namespace LieCharTwo.OddProducts

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

include p in
theorem uo : Rel U₂ O M₁ := by
  rw [(identify G p.internal p.data.torus).2.1,← WeightBlocks.full]
  apply on_blocks (W := W)
  intro j hj w hw a ha v _
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [Submodule.coe_smul_of_tower,smul_lie]
  apply Submodule.smul_mem
  by_cases z : j = 0
  · subst j; rw [p.zero,Submodule.coe_zero,zero_lie]; exact Submodule.zero_mem _
  obtain ⟨x,y,m,e⟩ := p.mark j z hj
  rw [e]
  have u := val G p ha
  have b := odd G p.data hj u rfl
  exact inside (A := fun a => range (N a)) (P := fun a => G.χ a t ≠ 0) (j := j+a) (b.trans_ne one_ne_zero)
    (SpecialRanks.mul G rfl (N j x) v) (by rw [← (m.move u rfl).1]; exact mem_range_self _ _)

include p in
theorem mo : Rel M₁ O Y₀ := by
  rw [(identify G p.internal p.data.torus).2.1,← WeightBlocks.full]
  apply on_blocks (W := W)
  intro a ha v hv b hb w _
  have g : G.χ (a+b) t = 0 := by rw [G.add _ p.data.torus.1,val G p ha,val G p hb,PencilElimination.twice (k := k)]
  refine inside (A := fun j => OddStabilizer.Y G i (r j)) (P := fun j => G.χ j t = 0) g (SpecialRanks.mul G rfl v w) ?_
  by_cases z : a+b = 0
  · have all (j) (h : j = 0) (u : W j) : u ∈ OddStabilizer.Y G i (r j) := by subst j; exact diagonal G p _
    exact all _ z _
  obtain ⟨x,y,m,e⟩ := p.mark _ z g
  rw [e]
  exact OddBrackets.mixed G p.data (val G p ha) m (by rw [add_right_comm,PencilSwitch.cancel,zero_add]) v hv w

include p in
theorem mm : Rel M₁ M₁ U₂ := by
  apply on_blocks (W := W)
  intro a ha v hv b hb w hw
  by_cases h : a = b
  · subst b; rw [OddBrackets.abelian G p.data p.rule v w hv hw]; exact Submodule.zero_mem _
  have g : G.χ (a+b) t = 0 := by rw [G.add _ p.data.torus.1,val G p ha,val G p hb,PencilElimination.twice (k := k)]
  have z := (plus (show Pair a b from ⟨nz G p.data (val G p ha),nz G p.data (val G p hb),h⟩)).1
  obtain ⟨x,y,m,e⟩ := p.mark _ z g
  refine inside (P := fun j => G.χ j t = 0) (A := fun j => k ∙ r j) g (SpecialRanks.mul G rfl v w) ?_
  rw [e]
  exact OddBrackets.line G p.data p.rank (val G p ha) m p.rule (by rw [add_right_comm,PencilSwitch.cancel,zero_add]) v hv w hw

noncomputable def product (A B : Submodule k L) :=
  Submodule.span k {z | ∃ x ∈ A, ∃ y ∈ B, ⁅x,y⁆ = z}

omit [FiniteDimensional k L] [CharP k 2] in
theorem span {A B C : Submodule k L} : product A B ≤ C ↔ Rel A B C := by
  rw [product,Submodule.span_le]
  constructor
  · intro h x hx y hy; exact h ⟨x,hx,y,hy,rfl⟩
  rintro h _ ⟨x,hx,y,hy,rfl⟩
  exact h _ hx _ hy

include p in
theorem generate : product M₁ M₁ = U₂ := by
  apply le_antisymm (span.mpr (mm G p))
  apply WeightBlocks.all
  intro j hj w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [Submodule.coe_smul_of_tower]
  apply Submodule.smul_mem
  by_cases z : j = 0
  · subst j; rw [p.zero,Submodule.coe_zero]; exact Submodule.zero_mem _
  obtain ⟨x,y,m,e⟩ := p.mark j z hj
  rw [e]
  have a := p.data.torus.2.1
  have b := odd G p.data hj a rfl
  have pos := (image G p.data p.rank a).1
  let : Nontrivial (range (N i)) := finrank_pos_iff.mp (by omega : 0 < finrank k (range (N i)))
  obtain ⟨⟨v,hv⟩,nv⟩ := exists_ne (0 : range (N i))
  obtain ⟨w,hw,q⟩ := OddBrackets.duality G p.data a m rfl v hv (fun u => nv (Subtype.ext u))
  have m1 : (v : L) ∈ M₁ := inside (a.trans_ne one_ne_zero) v hv
  have m2 : (w : L) ∈ M₁ := inside (b.trans_ne one_ne_zero) w hw
  exact Submodule.subset_span ⟨v,m1,w,m2,q⟩

include p in
theorem onto (hj : G.χ j t = 0) (nj : j ≠ 0) :
    M₁ = (O).map (LieAlgebra.ad k L (r j)) := by
  obtain ⟨x,y,m,e⟩ := p.mark j nj hj
  apply le_antisymm
  · apply WeightBlocks.all
    intro b hb v hv
    have g : j+(j+b) = b := by rw [← add_assoc,PencilSwitch.cancel,zero_add]
    obtain ⟨w,h⟩ := OddLine.onto G (odd G p.data hj (val G p hb) rfl) m g v hv
    rw [e]
    exact ⟨w,SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ w.property,odd G p.data hj (val G p hb) rfl]),h⟩
  rintro _ ⟨v,hv,rfl⟩
  have g : (r j : L) ∈ U₂ := inside hj _ (Submodule.mem_span_singleton_self _)
  exact uo G p _ g _ hv

end LieCharTwo.OddProducts
