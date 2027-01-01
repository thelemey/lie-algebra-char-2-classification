import LieCharTwo.WeightLines
import LieCharTwo.WeightPair

namespace LieCharTwo.WeightLabel

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)

open WeightPair

include q in
theorem thin (m : x ∈ K T i) : SectionRadical.Thin (T.X i) x := by
  obtain ⟨U,_,_,_,_,_,_,⟨d⟩⟩ := q.h.sections i i
  have n : FanoDirections.a ≠ 0 := by decide
  have l : x ∈ K T (U FanoDirections.a) := by rw [d.axis]; exact m
  have e := (GlobalThin.maps d n).sub l
  have s := (GlobalThin.test d n e).mpr (((GlobalThin.maps d n).test e).mp l)
  rwa [d.axis] at s

theorem zero (e : B q j u v = 0) : H q i u v = 0 := by
  by_cases z : v = 0
  · simp [H,z]
  obtain ⟨w,f⟩ := WeightPair.dual q j v z
  obtain ⟨l,g⟩ := thin q (pos q q.h.axis v)
  have a (x : E) : ∃ c : k, H q i x v = c • l := by
    rw [H,PencilJacobi.symm (k := k)]
    exact g _ (q.neg _ q.h.axis x)
  obtain ⟨s,b⟩ := a w
  obtain ⟨c,t⟩ := a u
  change q.χ j.val (H q i w v) = 1 at f
  change q.χ j.val (H q i u v) = 0 at e
  rw [b,map_smul,smul_eq_mul] at f
  rw [t,map_smul,smul_eq_mul] at e
  rw [t,(mul_eq_zero.mp e).resolve_right (fun e => (zero_ne_one : (0 : k) ≠ 1) (by simpa [e] using f)),zero_smul]

structure Label (q : Chart T i r t E) (j : J r) (w : L) : Prop where
  tor : w ∈ T.H
  zero : q.χ i w = 0
  unit : q.χ j.val w = 1
  nz : ∀ l : J r, q.χ l.val w ≠ 0
  scale : ∀ (l : J r) (u v : E), B q l u v = q.χ l.val w * B q j u v

theorem label : ∃ w, Label q j w := by
  letI : Nontrivial E := finrank_pos_iff.mp (by rw [q.dim]; decide : 0 < finrank k E)
  obtain ⟨v,nv⟩ := exists_ne (0 : E)
  obtain ⟨u,e⟩ := WeightPair.dual q j v nv
  have f (l : J r) (x y : E) : B q l x y = B q l u v * B q j x y := by
    refine WeightLines.scale (B q j) (B q l) (WeightPair.dual q j) (sym q j) (sym q l) ?_ e x y
    intro a b r
    change q.χ l.val (H q i a b) = 0
    rw [zero q j a b r,map_zero]
  refine ⟨H q i u v,tor q q.h.axis u v,van q q.h.axis u v,e,?_,f⟩
  intro l n
  obtain ⟨x,hx⟩ := WeightPair.dual q l v nv
  change B q l u v = 0 at n
  rw [f,n,zero_mul] at hx
  exact zero_ne_one hx

variable {w : L} (d : Label q j w)

include d in
theorem injective : Set.InjOn (fun a => q.χ a w) {a | r a = 0} := by
  intro a ha b hb e
  change r a = 0 at ha
  change r b = 0 at hb
  change q.χ a w = q.χ b w at e
  by_contra n
  apply d.nz ⟨a+b,SectionWeights.nz n,by rw [q.h.add,ha,hb,zero_add]⟩
  change q.χ (a+b) w = 0
  rw [q.sum,e,PencilElimination.twice (k := k)]

include ha in
theorem separate (hx : x ∈ T.H) (ax : q.χ a x = 0) (g : ∀ l : J r, q.χ l.val x = 0) : x = 0 := by
  have even (b) (h : r b = 0) : q.χ b x = 0 := by
    by_cases n : b = 0
    · rw [n,origin]
    exact g ⟨b,n,h⟩
  apply q.sep _ hx
  intro b
  rcases AxisLabels.bit.mp (q.h.bit b) with e|e
  · exact even _ e
  have f := even (b+a) (by rw [q.h.add,e,ha,PencilElimination.twice (k := k)])
  rwa [q.sum,ax,add_zero] at f

include ha d in
theorem diagonal : H q a u v = B q j u v • (w + q.χ a w • t) := by
  apply sub_eq_zero.mp
  apply separate q ha (T.H.sub_mem (tor q ha u v)
    (T.H.smul_mem _ (T.H.add_mem d.tor (T.H.smul_mem _ q.h.tor))))
  · rw [map_sub,van q ha u v,map_smul,map_add,map_smul,bit,ha,smul_eq_mul,smul_eq_mul,mul_one,
      PencilElimination.twice (k := k),mul_zero,sub_zero]
  intro l
  rw [map_sub,WeightPair.eval q l ha u v,d.scale,map_smul,map_add,map_smul,bit,l.property.2,
    smul_zero,add_zero,smul_eq_mul,mul_comm,sub_self]

end LieCharTwo.WeightLabel
