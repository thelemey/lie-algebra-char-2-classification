import LieCharTwo.WeightEven

namespace LieCharTwo.WeightEdges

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

include ha d in
theorem mixed : Rep q l (q.χ l.val w • phi β u v + (q.χ a w * β u v) • (1 : End k E))
    (cross q l a u v) := by
  let A := q.χ l.val w • phi β u v + (q.χ a w * β u v) • (1 : End k E)
  have t := alternating q j
  have g : A ∈ operators β := Submodule.add_mem _ (Submodule.smul_mem _ _ (wedge β u v)) (Submodule.smul_mem _ _
    (show (1 : End k E) ∈ operators β from fun x => t x))
  obtain ⟨f⟩ := SymplecticFour.make β (nondeg q j) t (sym q j) q.dim
  obtain ⟨x,hx,_⟩ := realize q j d f l g
  have p : SymplecticFour.tau β f A = q.χ l.val w * β u v := by
    unfold A
    rw [map_add,map_smul,SymplecticFour.trace β t (sym q j) q.dim f,map_smul,
      SymplecticFour.scalar,smul_zero,add_zero,smul_eq_mul]
  have m := inside q l ha u v
  obtain ⟨c,e⟩ := faithful q l ha (Submodule.sub_mem _ m hx.inside) (by
    intro z
    rw [sub_lie,WeightWedge.action q l ha,WeightAction.positive q j ha d f l g hx z,p,
      ← mul_assoc,div_mul_cancel₀ _ (d.nz l),d.scale l,d.scale l]
    unfold A
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,one_apply_eq_self,
      SymplecticFour.apply,add_assoc,PencilElimination.twice (k := k),add_zero,
      smul_add,smul_smul,smul_smul,sub_self])
  refine ⟨m,fun z => ?_⟩
  have s : ⁅cross q l a u v - x,q.Z i z⁆ = 0 := by
    rw [e,smul_lie,EvenShift.kill q.h l q.h.axis (q.high l) (pos q q.h.axis z),smul_zero]
  rw [sub_lie,sub_eq_zero,hx.act] at s
  exact s

variable (m n : J r)

theorem identity (e : n.val = m.val+l.val) : Rep q n (1 : End k E) ⁅q.s m,q.x l⁆ := by
  have b := T.bracket_mem (q.high m).1.1 (q.low l)
  rw [← e] at b
  refine ⟨(WeightOuter.test q n b).mpr ?_,fun u => ?_⟩
  · exact EvenCentral.commute q.h n m l (WeightOuter.thin q n) (q.high m) (q.low l)
  have a := q.h.axis
  have g := EvenShift.kill q.h m a (q.high m) (pos q a u)
  have t : ⁅q.s m,⁅q.x l,q.Z i u⁆ - q.V (l.val+i) u⁆ = 0 :=
    EvenShift.kill q.h m (EvenShift.add q.h l a) (q.high m) (WeightShifts.down q.h l a q.toAtlas u)
  rw [lie_sub,sub_eq_zero,q.up m _ (EvenShift.add q.h l a)] at t
  rw [lie_lie,g,lie_zero,sub_zero,t,e,one_apply_eq_self,add_assoc]

include d hd hy in
theorem against (hx : Rep q l (1 : End k E) x) : ⁅y,x⁆ = τ D • t := by
  have e : (1 : End k E) ∈ operators β := fun x => alternating q j x
  obtain ⟨c,a,b⟩ := WeightEven.same q j d f l hd hy e hx
  erw [GradedEven.matrix,sub_self D,zero_add,SymplecticFour.scalar,zero_smul,add_zero] at b
  have z := congrArg (fun A : End k E => β (A f.x) f.y) b
  simp only [LinearMap.smul_apply,one_apply_eq_self,map_smul,f.xy,smul_eq_mul,mul_one] at z
  rw [a,z]

include d hd hy in
theorem lower (e : n.val = m.val+l.val) :
    ⁅y,q.x m⁆ - (q.χ n.val w / q.χ l.val w * τ D) • q.x n ∈ GlobalStab.plane T i n.val := by
  have a := T.bracket_mem hy.inside.1 (q.low m)
  rw [add_comm,← e] at a
  apply (WeightOuter.test q n (Submodule.sub_mem _ a (Submodule.smul_mem _ _ (q.low n)))).mpr
  have b : m.val = n.val+l.val := by rw [e,add_assoc,SectionWeights.twice,add_zero]
  have c : l.val = n.val+m.val := by rw [e,add_right_comm,SectionWeights.twice,zero_add]
  have z := against q j d f l hd hy (identity q m n l c)
  have a₀ := edge q j d f l hd hy n m b
  have s : q.χ n.val w / q.χ l.val w = q.χ m.val w / q.χ l.val w + 1 := by
    rw [e,q.sum,add_div,div_self (d.nz l)]
  rw [lie_sub,leibniz_lie,a₀,smul_lie,z,lie_smul,q.eq,q.eq,s,add_mul,one_mul,add_smul,sub_self]

end LieCharTwo.WeightEdges
