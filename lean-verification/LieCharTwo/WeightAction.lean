import LieCharTwo.WeightRep

namespace LieCharTwo.WeightAction

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)
open WeightPair
open WeightOuter WeightWedge SymplecticFour SymplecticSix

variable {w : L} (d : WeightLabel.Label q j w) (f : SymplecticFour.Frame (B q j))
  (l : J r) {D F : End k E}

local notation "β" => B q j
local notation "τ" => SymplecticFour.tau β f
open WeightRep

variable (hd : D ∈ operators (B q j)) (hy : Rep q l D y)

include ha d hd hy in
theorem shift (m : J r) : ⁅⁅y,q.s m⁆,q.V a u⁆ =
    q.Z (l.val+(m.val+a)) ((q.χ (m.val+l.val) w / q.χ l.val w * τ D) • u) := by
  rw [PencilJacobi.symm (k := k) y]
  by_cases z : m.val = l.val
  · have e := (WeightOuter.test q l hy.inside.1).mp hy.inside
    obtain rfl : m = l := Subtype.ext z
    rw [e,zero_lie,SectionWeights.twice,origin,zero_div,zero_mul,zero_smul,map_zero]
  let n : J r := ⟨m.val+l.val,SectionWeights.nz z,by rw [q.h.add,m.property.2,l.property.2,zero_add]⟩
  rw [edge q j d f l hd hy m n rfl,smul_lie,q.up n _ ha,map_smul,← add_assoc,add_comm l.val]

def Pos (w : L) (f : SymplecticFour.Frame β) (l : J r) (D : End k E) (y : L) (a : Index n) := ∀ u : E,
  ⁅y,q.Z a u⁆ = q.Z (l.val+a) (D u + (q.χ a w / q.χ l.val w * SymplecticFour.tau β f D) • u)

def Neg (w : L) (f : SymplecticFour.Frame β) (l : J r) (D : End k E) (y : L) (a : Index n) := ∀ u : E,
  ⁅y,q.V a u⁆ - q.V (l.val+a) (D u + (q.χ (l.val+a) w / q.χ l.val w * SymplecticFour.tau β f D) • u) ∈ K T (l.val+a)

include ha d hd hy in
theorem step (m : J r) : Pos q j w f l D y (m.val+a) ↔ Neg q j w f l D y a := by
  let c := q.χ (m.val+l.val) w / q.χ l.val w * τ D
  have g := EvenShift.add q.h l ha
  have z (u : E) : ⁅q.s m,⁅y,q.V a u⁆⁆ = ⁅y,q.Z (m.val+a) u⁆ - q.Z (l.val+(m.val+a)) (c • u) := by
    rw [← q.up m _ ha,leibniz_lie y,shift q j ha u d f l hd hy,add_sub_cancel_left]
  have t (u v : E) : ⁅y,q.V a u⁆ - q.V (l.val+a) v ∈ K T (l.val+a) ↔
      ⁅y,q.Z (m.val+a) u⁆ = q.Z (l.val+(m.val+a)) (v + c • u) := by
    rw [← WeightShifts.test q.h m g q.toAtlas.toDual (Submodule.sub_mem _
      (T.bracket_mem hy.inside.1 (q.neg _ ha u)) (q.neg _ g v))]
    change ⁅q.s m,⁅y,q.V a u⁆ - q.V (l.val+a) v⁆ = 0 ↔ _
    rw [lie_sub,z,q.up m _ g,add_left_comm m.val l.val,sub_eq_zero,sub_eq_iff_eq_add,map_add]
  have e : q.χ (l.val+a) w + q.χ (m.val+l.val) w = q.χ (m.val+a) w := by
    rw [← q.sum,add_comm,add_assoc,SectionWeights.back]
  apply forall_congr'
  intro u
  rw [t,add_assoc,← add_smul,show q.χ (l.val+a) w / q.χ l.val w * τ D + c =
      q.χ (m.val+a) w / q.χ l.val w * τ D by unfold c; rw [← add_mul,← add_div,e]]

include q ha in
theorem path : ∃ v m : J r, v.val+(m.val+i) = a := by
  obtain ⟨l,m,n⟩ := WeightAtlas.pair q.h
  obtain ⟨m,z⟩ : ∃ m : J r, a ≠ m.val+i := by
    by_cases e : a = l.val+i
    · exact ⟨m,fun f => n (add_right_cancel (e.symm.trans f))⟩
    exact ⟨l,e⟩
  let v : J r := ⟨a+(m.val+i),SectionWeights.nz z,by
    rw [q.h.add,ha,EvenShift.add q.h m q.h.axis,PencilElimination.twice (k := k)]⟩
  exact ⟨v,m,by change a+(m.val+i)+(m.val+i) = a; rw [add_assoc,SectionWeights.twice,add_zero]⟩

include ha d hd hy in
theorem positive : Pos q j w f l D y a := by
  obtain ⟨v,m,e⟩ := path q ha
  have g := EvenShift.add q.h m q.h.axis
  have t := step q j g d f l hd hy m
  rw [SectionWeights.back] at t
  rw [← e]
  apply (step q j g d f l hd hy v).mpr
  apply t.mp
  intro u
  rw [d.zero,zero_div,zero_mul,zero_smul,add_zero,hy.act]

include ha d hd hy in
theorem negative : Neg q j w f l D y a :=
  (step q j ha d f l hd hy l).mp (positive q j (EvenShift.add q.h l ha) d f l hd hy)

end LieCharTwo.WeightAction
