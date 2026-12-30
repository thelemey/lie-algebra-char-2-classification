import LieCharTwo.OddLayers

namespace LieCharTwo.OddGlobal

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}

def Rel (A B C : Submodule k L) := ∀ x ∈ A, ∀ y ∈ B, ⁅x,y⁆ ∈ C

omit [FiniteDimensional k L] [CharP k 2] in
theorem on_blocks {P Q : I → Prop} {A B : ∀ j, Submodule k (W j)} {C : Submodule k L}
    (h : ∀ j, P j → ∀ u ∈ A j, ∀ a, Q a → ∀ v ∈ B a, ⁅(u : L),(v : L)⁆ ∈ C) :
    Rel (block A P) (block B Q) C := by
  intro x hx y hy
  have t : block A P ≤ C.comap (LieAlgebra.ad k L y) := by
    apply WeightBlocks.all
    intro j hj u hu
    have g : block B Q ≤ C.comap (LieAlgebra.ad k L u) :=
      WeightBlocks.all (fun a ha v hv => h j hj u hu a ha v hv)
    change ⁅y,(u : L)⁆ ∈ C
    rw [← lie_skew]
    exact C.neg_mem (g hy)
  rw [← lie_skew]
  exact C.neg_mem (t hx)

set_option maxHeartbeats 600000 in
include p in
theorem ym : Rel (Y G i t r) (M G N t) (M G N t) := by
  apply on_blocks (W := W)
  intro j hj w hw a ha v hv
  by_cases z : j = 0
  · subst j
    rw [G.act _ w.property _ _ v.property]
    exact Submodule.smul_mem _ _ (inside (A := fun a => range (N a)) (P := fun a => G.χ a t ≠ 0) ha v hv)
  obtain ⟨x,y,m,e⟩ := p.mark j z hj
  rw [e] at hw
  have f := val G p ha
  have b := odd G p.data hj f rfl
  exact inside (A := fun a => range (N a)) (P := fun a => G.χ a t ≠ 0) (j := j+a) (show G.χ (j+a) t ≠ 0 from b.trans_ne one_ne_zero) (SpecialRanks.mul G rfl w v)
    ((OddStabilizer.stable G p.data p.rank f m rfl w).mp hw v hv)

include p in
theorem stab (hx : x ∈ eig t (0 : k)) : x ∈ Y G i t r ↔ ∀ v ∈ M G N t, ⁅x,v⁆ ∈ M G N t := by
  refine ⟨ym G p x,?_⟩
  intro h
  rw [(identify G p.internal p.data.torus).1] at hx
  apply build p.internal hx
  intro j hj
  by_cases z : j = 0
  · subst j; exact diagonal G p _
  obtain ⟨u,v,m,e⟩ := p.mark j z hj
  rw [e]
  apply (OddStabilizer.stable G p.data p.rank p.data.torus.2.1 m rfl _).mpr
  intro w hw
  have a : G.χ i t ≠ 0 := p.data.torus.2.1.trans_ne one_ne_zero
  have g : (w : L) ∈ M G N t := inside a w hw
  have b : proj p.internal (j+i) ⁅x,(w : L)⁆ = SpecialRanks.mul G rfl (proj p.internal j x) w :=
    Subtype.ext (WeightBlocks.bracket p.internal G w.property j)
  rw [← b]
  exact odd_mem G p (h _ g) _

omit [FiniteDimensional k L] in
include p in
theorem um : Rel (U G t r) (M G N t) ⊥ := by
  apply on_blocks (W := W)
  intro j hj w hw a ha v hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [Submodule.mem_bot,Submodule.coe_smul_of_tower,smul_lie]
  by_cases z : j = 0
  · subst j; rw [p.zero,Submodule.coe_zero,zero_lie,smul_zero]
  obtain ⟨x,y,m,e⟩ := p.mark j z hj
  rw [e,(OddLine.iff_zero G (val G p ha) m).mpr hv,smul_zero]

include p in
theorem faithful {z : W 0} (kill : ∀ a, G.χ a t = 1 → ∀ v ∈ range (N a), ⁅(z : L),(v : W a).val⁆ = 0) : z = 0 := by
  have all (a : I) (ha : G.χ a t = 1) : G.χ a z = 0 := by
    have g := (image G p.data p.rank ha).1
    let : Nontrivial (range (N a)) := finrank_pos_iff.mp (by omega : 0 < finrank k (range (N a)))
    obtain ⟨⟨v,hv⟩,nv⟩ := exists_ne (0 : range (N a))
    have e := kill a ha v hv
    rw [G.act _ z.property _ _ v.property] at e
    exact (smul_eq_zero.mp e).resolve_right (fun g => nv (Subtype.ext (Subtype.ext g)))
  apply Subtype.ext
  apply G.sep _ z.property
  intro a
  rcases values G p.data.torus a with h|h
  · have g := all (a+i) (odd G p.data h p.data.torus.2.1 rfl)
    rwa [G.add _ z.property,all i p.data.torus.2.1,add_zero] at g
  exact all a h

include p in
theorem kernel (hx : x ∈ eig t (0 : k)) : x ∈ U G t r ↔ ∀ v ∈ M G N t, ⁅x,v⁆ = 0 := by
  refine ⟨fun h v hv => um G p x h v hv,?_⟩
  intro h
  have kill (j a) (ha : G.χ a t = 1) (v : W a) (hv : v ∈ range (N a)) : ⁅(proj p.internal j x : L),(v : L)⁆ = 0 := by
    have g : (v : L) ∈ M G N t := inside (show G.χ a t ≠ 0 from ha.trans_ne one_ne_zero) v hv
    rw [← WeightBlocks.bracket p.internal G v.property,h _ g,WeightBlocks.zero,Submodule.coe_zero]
  rw [(identify G p.internal p.data.torus).1] at hx
  apply build p.internal hx
  intro j hj
  by_cases z : j = 0
  · subst j; rw [faithful G p (kill 0)]; exact Submodule.zero_mem _
  obtain ⟨u,v,m,e⟩ := p.mark j z hj
  rw [e]
  have a := p.data.torus.2.1
  exact OddStabilizer.kernel G p.data p.rank a m rfl _ (kill _ _ a) (kill _ _ (odd G p.data hj a rfl))

include p in
theorem exact_action (hx : x ∈ eig t (0 : k)) (kill : ∀ v ∈ eig t (1 : k), ⁅x,v⁆ = 0) : x = 0 := by
  have hit := (kernel G p hx).mpr (fun v hv => kill v ((OddLayers.sub G p).2.2 hv))
  have z (j : I) : proj p.internal j x = 0 := by
    obtain ⟨h,n⟩ := member p.internal hit j
    by_cases hj : G.χ j t = 0
    · obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
      by_cases a : j = 0
      · subst j; rw [← e,p.zero,smul_zero]
      obtain ⟨v,w,m,g⟩ := p.mark j a hj
      have hi := p.data.torus.2.1
      have pos := (image G p.data p.rank (odd G p.data hj hi rfl)).1
      let : Nontrivial (range (N (j+i))) := finrank_pos_iff.mp (by omega : 0 < finrank k (range (N (j+i))))
      obtain ⟨⟨b,hb⟩,nb⟩ := exists_ne (0 : range (N (j+i)))
      obtain ⟨u,hu⟩ := OddLine.onto G hi m rfl b hb
      have h : (u : L) ∈ eig t (1 : k) := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ u.property,hi])
      have q := WeightBlocks.bracket (x := x) p.internal G u.property j
      rw [kill _ h,WeightBlocks.zero,Submodule.coe_zero,← e,g,Submodule.coe_smul_of_tower,smul_lie,hu] at q
      have q0 := (smul_eq_zero.mp q.symm).resolve_right (fun k => nb (Subtype.ext (Subtype.ext k)))
      rw [← e,q0,zero_smul]
    exact n hj
  classical
  let := DirectSum.IsInternal.chooseDecomposition W p.internal
  rw [← DirectSum.sum_support_decompose W x]
  exact Finset.sum_eq_zero fun j _ => congrArg Subtype.val (z j)

end LieCharTwo.OddGlobal
