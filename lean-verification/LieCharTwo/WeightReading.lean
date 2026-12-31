import LieCharTwo.WeightShifts

namespace LieCharTwo.WeightReading

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

structure Chart (T : Frame k L n) (i : Index n) (r : Index n → k) (t : L) (E : Type*)
    [AddCommGroup E] [Module k E] extends WeightShifts.Atlas T i r t E where
  h : Special T i r t
  χ : Index n → L →ₗ[k] k
  sum : ∀ i j x, χ (i+j) x = χ i x + χ j x
  sep : ∀ x ∈ T.H, (∀ a, χ a x = 0) → x = 0
  act : ∀ x ∈ T.H, ∀ i, ∀ y ∈ T.X i, ⁅x,y⁆ = χ i x • y

theorem make [IsAlgClosed k] [LieAlgebra.IsSimple k L] (h : Special T i r t) :
    Nonempty (Chart T i r t (WeightReturn.W T r i)) := by
  obtain ⟨q⟩ := WeightShifts.exists_atlas h
  obtain ⟨χ,m,e,f⟩ := FrameDiagonal.all_characters T h.self
  exact ⟨{ toAtlas := q, h := h, χ := χ, sum := m, sep := e, act := f }⟩

variable (q : Chart T i r t E) (j : J r) (ha : r a = 1)

theorem origin (x : L) : q.χ 0 x = 0 := by
  have g := q.sum 0 0 x
  rwa [zero_add,PencilElimination.twice (k := k)] at g

theorem bit (a : Index n) : q.χ a t = r a := by
  by_cases z : a = 0
  · rw [z,origin,GlobalCount.zero q.h]
  have e : finrank k (T.X a) = 8 := q.h.full.2 _ z
  haveI : Nontrivial (T.X a) := finrank_pos_iff.mp (by omega : 0 < finrank k (T.X a))
  obtain ⟨u,n⟩ := exists_ne (0 : T.X a)
  exact smul_left_injective k (show (u : L) ≠ 0 from fun e => n (Subtype.ext e))
    ((q.act _ q.h.tor _ _ u.property).symm.trans (q.h.act _ _ u.property))

include ha in
theorem pos (v : E) : q.Z a v ∈ K T a := WeightShifts.pos ha q.toAtlas v

include ha in
theorem wt (v : E) : q.Z a v ∈ T.X a := GlobalThin.sub _ _ (pos q ha v)

variable {Q : Type*} [LieRing Q] [LieAlgebra k Q] [FiniteDimensional k Q]
  {U : FanoDirections.I →+ Index n} (d : GlobalSection.Local T i r U Q)

theorem read (m : x ∈ T.H) (l : FanoDirections.I) : q.χ (U l) x = d.G.χ l (d.f x) := by
  have hx : x ∈ T.X (U 0) := by rw [map_zero]; exact m
  have u := GlobalSection.mem d hx
  by_cases z : l = 0
  · subst l
    have e := d.G.add _ u 0 0
    rw [zero_add,PencilElimination.twice (k := k)] at e
    rw [map_zero,origin,e]
  haveI : Nontrivial (d.W l) := finrank_pos_iff.mp (by rw [d.G.dim l z]; decide : 0 < finrank k (d.W l))
  obtain ⟨v,nv⟩ := exists_ne (0 : d.W l)
  obtain ⟨w,b,e⟩ := GlobalSection.lift d v.property
  have a : d.f w ≠ 0 := fun l => nv (Subtype.ext (e.symm.trans l))
  apply smul_left_injective k a
  dsimp only
  rw [← map_smul,← q.act _ m _ _ b,d.lie _ (d.sub _ hx) _ (d.sub _ b),d.G.act _ u _ _ (GlobalSection.mem d b)]

theorem diag (m : x ∈ T.X a) (l : y ∈ T.X a) : q.χ a ⁅x,y⁆ = 0 := by
  obtain ⟨U,j,_,_,_,e,_,⟨d⟩⟩ := q.h.sections a i
  subst a
  rw [read q d (T.same_mem_H m l),d.lie _ (d.sub _ m) _ (d.sub _ l)]
  exact PencilSwitch.diag d.G (GlobalSection.mem d m) (GlobalSection.mem d l)

include ha in
theorem dual (m : x ∈ T.X a) (nx : x ≠ 0) : ∃ y ∈ T.X a, q.χ j.val ⁅x,y⁆ = 1 := by
  obtain ⟨l,nl,el⟩ := j
  obtain ⟨U,u,v,_,_,e,f,⟨d⟩⟩ := q.h.sections a l
  subst l; subst a
  have z : v ≠ 0 := fun e => nl (by rw [e,map_zero])
  have y := (d.parity u).trans ha
  have g := (d.parity v).trans el
  have p := PencilTwist.flip (OddNeighbors.pair d.G d.layers.data z g y)
  have w := SpecialForms.regular d.G d.layers.data p (fun h => zero_ne_one (h.1.symm.trans y))
  have b : GlobalMaps.elem d m ≠ 0 := fun h =>
    nx (GlobalSection.zero d (d.sub _ m) (congrArg Subtype.val h))
  obtain ⟨v',r⟩ := CentralWitness.dual _ w _ b
  obtain ⟨z,l,e⟩ := GlobalSection.lift d v'.property
  refine ⟨z,l,?_⟩
  change q.χ (U v) ⁅x,z⁆ = 1
  rw [read q d (T.same_mem_H m l),d.lie _ (d.sub _ m) _ (d.sub _ l),e]
  exact r

end LieCharTwo.WeightReading
