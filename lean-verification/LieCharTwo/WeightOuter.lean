import LieCharTwo.WeightLabel

namespace LieCharTwo.WeightOuter
open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)
open WeightPair

theorem nz : q.s j ≠ 0 := by
  intro e
  have g := q.eq j
  rw [e,zero_lie] at g
  exact (zero_ne_one : (0 : k) ≠ 1) (((map_zero (q.χ i)).symm.trans
    (congrArg (q.χ i) g)).trans ((bit q i).trans q.h.axis))

theorem span : GlobalStab.line T i j.val = k ∙ q.s j := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (SpanOne.le (q.high j))
  rw [finrank_span_singleton (nz q j)]
  obtain ⟨U,u,_,_,_,e,_,⟨d⟩⟩ := q.h.sections j.val j.val
  have nu : u ≠ 0 := fun w => j.property.1 (by rw [← e,w,map_zero])
  have g := (GlobalStab.sizes d nu (by rw [e,j.property.2])).1
  rw [e] at g
  exact g.le

theorem test (hx : x ∈ T.X j.val) : x ∈ GlobalStab.plane T i j.val ↔ ⁅q.s j,x⁆ = 0 := by
  constructor
  · intro l
    rw [← lie_skew,l.2 _ (q.high j),neg_zero]
  intro e
  refine ⟨hx,fun y m => ?_⟩
  rw [span q] at m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
  rw [lie_smul,← lie_skew,e,neg_zero,smul_zero]

theorem member : q.s j ∈ GlobalStab.plane T i j.val :=
  (test q j (q.high j).1.1).mpr (lie_self _)

theorem thin : q.s j ∈ K T j.val := EvenMoves.thin q.h j q.toAtlas.toDual

theorem uu (l : J r) : ⁅q.s j,q.s l⁆ = 0 :=
  EvenCentral.central q.h j.property.1 l.property.1 j.property.2 l.property.2 (thin q j) (q.high l)

include ha in
theorem positive : ⁅q.Z (j.val+a) u,q.Z a v⁆ = B q j u v • q.s j := by
  have e := EvenShift.kill q.h j ha (q.high j) (pos q ha v)
  have f := leibniz_lie (q.s j) (q.V a u) (q.Z a v)
  rw [e,lie_zero,add_zero,q.up j _ ha,PencilJacobi.symm (k := k) (q.s j)] at f
  exact f.symm.trans ((q.act _ (tor q ha u v) j.val _ (q.high j).1.1).trans
    (by rw [WeightPair.eval q j ha u v]))

include ha in
theorem negative :
    ⁅q.V a u,q.V (j.val+a) v⁆ - B q j u v • q.x j ∈ GlobalStab.plane T i j.val := by
  have b := EvenShift.add q.h j ha
  have l := T.bracket_mem (q.neg _ ha u) (q.neg _ b v)
  rw [add_left_comm,SectionWeights.twice,add_zero] at l
  apply (test q j ((T.X j.val).sub_mem l ((T.X j.val).smul_mem _ (q.low j)))).mpr
  obtain ⟨c,e⟩ := axis q j l
  rw [lie_sub,e,lie_smul,q.eq]
  rw [leibniz_lie,q.up j _ ha,q.up j _ b,SectionWeights.back,PencilJacobi.symm (k := k) (q.Z (j.val+a) u)] at e
  change H q (j.val+a) v u + H q a u v = c • t at e
  have g := congrArg (q.χ a) e
  have f := q.sum j.val (j.val+a) (H q (j.val+a) v u)
  rw [SectionWeights.back,van q b v u,add_zero,WeightPair.eval q j b v u] at f
  rw [map_add,van q ha u v,add_zero,f,sym q j v u,map_smul,bit,ha,smul_eq_mul,mul_one] at g
  rw [g,sub_self]

end LieCharTwo.WeightOuter
