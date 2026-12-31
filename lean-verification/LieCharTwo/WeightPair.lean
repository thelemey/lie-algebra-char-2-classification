import LieCharTwo.WeightReading

namespace LieCharTwo.WeightPair

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)

noncomputable def H (a : Index n) (u v : E) := ⁅q.V a u,q.Z a v⁆

include ha in
theorem tor : H q a u v ∈ T.H := T.same_mem_H (q.neg a ha u) (wt q ha v)

include ha in
theorem van : q.χ a (H q a u v) = 0 := diag q (q.neg a ha u) (wt q ha v)

theorem axis (hx : x ∈ T.X j.val) : ∃ c : k, ⁅q.s j,x⁆ = c • t := by
  obtain ⟨l,nl,el⟩ := j
  obtain ⟨U,p,w,B,Z,g,_,⟨d⟩⟩ := q.h.sections l l
  subst l
  have n : p ≠ 0 := fun h => nl (by rw [h,map_zero])
  have e := q.high ⟨U p,nl,el⟩
  have m := (GlobalStab.line_map d n el).sub e
  have b : q.s ⟨U p,nl,el⟩ ∈ K T (U p) := by
    apply ((GlobalThin.maps d n).test m).mpr
    obtain ⟨c,s⟩ := Submodule.mem_span_singleton.mp (((GlobalStab.line_map d n el).test m).mp e)
    obtain ⟨x,y,t,f⟩ := d.layers.mark p n ((d.parity p).trans el)
    rw [← s,f,mem_ker,map_smul,d.layers.data.nil,smul_zero]
  have z := (EvenCentral.mixed q.h nl nl el el b hx).resolve_right (fun a => a.1 rfl)
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp z.2
  exact ⟨c,e.symm⟩

include ha in
theorem compare : ∃ c : k, H q a u v + H q (j.val+a) v u = c • t := by
  have f := EvenShift.add q.h j ha
  have g := T.bracket_mem (q.neg a ha u) (q.neg _ f v)
  rw [add_left_comm,SectionWeights.twice,add_zero] at g
  obtain ⟨c,e⟩ := axis q j g
  rw [leibniz_lie,q.up j _ ha,q.up j _ f,SectionWeights.back,
    PencilJacobi.symm (k := k) (q.Z (j.val+a) u),add_comm] at e
  exact ⟨c,e⟩

include ha in
theorem flip (hb : r b = 1) (n : b ≠ a) (l : J r) :
    q.χ l.val (H q a u v) = q.χ l.val (H q b v u) := by
  let j : J r := ⟨b+a,SectionWeights.nz n,by rw [q.h.add,hb,ha,PencilElimination.twice (k := k)]⟩
  obtain ⟨c,e⟩ := compare q j ha u v
  have g := congrArg (q.χ l.val) e
  rw [show j.val+a = b by change b+a+a = b; rw [add_assoc,SectionWeights.twice,add_zero],map_add,
    map_smul,bit,l.property.2,smul_zero,← eq_neg_iff_add_eq_zero,PencilTable.minus] at g
  exact g

include ha in
theorem symmetric (l : J r) : q.χ l.val (H q a u v) = q.χ l.val (H q a v u) := by
  obtain ⟨j,m,n⟩ := WeightAtlas.pair q.h
  have b := EvenShift.add q.h j ha
  have c := EvenShift.add q.h m ha
  have jb : j.val+a ≠ a := fun e => j.property.1 (add_right_cancel (e.trans (zero_add _).symm))
  have mc : m.val+a ≠ a := fun e => m.property.1 (add_right_cancel (e.trans (zero_add _).symm))
  exact (flip q ha u v b jb l).trans ((flip q b v u c (fun e => n (add_right_cancel e.symm)) l).trans
    (flip q c u v ha mc.symm l))

noncomputable def B : LinearMap.BilinForm k E :=
  LinearMap.mk₂ k (fun u v : E => q.χ j.val (H q i u v))
    (by intros; simp only [H,map_add,add_lie]) (by intros; simp only [H,map_smul,smul_lie])
    (by intros; simp only [H,map_add,lie_add]) (by intros; simp only [H,map_smul,lie_smul])

theorem sym : B q j u v = B q j v u := symmetric q q.h.axis u v j

include ha in
theorem eval : q.χ j.val (H q a u v) = B q j u v := by
  by_cases n : i = a
  · subst a; rfl
  exact (flip q ha u v q.h.axis n j).trans (sym q j v u)

include q ha in
theorem same (m : x ∈ K T a) (l : y ∈ K T a) : ⁅x,y⁆ = 0 := by
  have g : x ∈ GlobalStep.piece T i r 1 a := by simp [GlobalStep.piece,ha,m]
  have f : y ∈ GlobalStep.piece T i r 1 a := by simp [GlobalStep.piece,ha,l]
  have e := GlobalBracket.local_bracket q.h.sections 1 1 _ _ g f
  simpa [GlobalStep.piece,SectionWeights.twice,GlobalCount.zero q.h,GlobalMember.high] using e

theorem dual (n : v ≠ 0) : ∃ u, B q j u v = 1 := by
  have g := q.h.axis
  have z : q.Z i v ≠ 0 := fun e => n ((q.inj i) (e.trans (map_zero _).symm))
  obtain ⟨x,m,e⟩ := WeightReading.dual q j g (wt q g v) z
  obtain ⟨u,h,_⟩ := WeightShifts.coordinates q.h g q.toAtlas m
  have f := same q g h (pos q g v)
  change ⁅x-q.V i u,q.Z i v⁆ = 0 at f
  rw [sub_lie,sub_eq_zero] at f
  refine ⟨u,?_⟩
  change q.χ j.val ⁅q.V i u,q.Z i v⁆ = 1
  rw [← f,PencilJacobi.symm (k := k)]
  exact e

theorem nondeg : (B q j).Nondegenerate := by
  have l (v : E) (hv : ∀ u, B q j u v = 0) : v = 0 := by
    by_contra n
    obtain ⟨u,e⟩ := dual q j v n
    exact zero_ne_one ((hv u).symm.trans e)
  exact ⟨fun u a => l u (fun v => (sym q j v u).trans (a v)),l⟩

end LieCharTwo.WeightPair
