import LieCharTwo.WeightAction
import LieCharTwo.GradedEven

namespace LieCharTwo.WeightEven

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

open GradedEven

variable (m n : J r) (hf : F ∈ operators (B q j)) (hx : Rep q m F x)

include d hd hy hf hx in
theorem action : ⁅⁅y,x⁆,q.Z i u⁆ = q.Z (l.val+m.val+i)
    (matrix D F (q.χ m.val w / q.χ l.val w * τ D) (q.χ l.val w / q.χ m.val w * τ F) u) := by
  have a := q.h.axis
  rw [lie_lie,hx.act,hy.act,WeightAction.positive q j (EvenShift.add q.h m a) d f l hd hy,
    WeightAction.positive q j (EvenShift.add q.h l a) d f m hf hx,
    q.sum,q.sum,d.zero,add_zero,add_zero,add_left_comm m.val l.val,
    ← add_assoc,← map_sub,matrix,LinearMap.add_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    sub_eq_add_neg,sub_eq_add_neg,plus (k := k),plus (k := k)]
  congr 1
  abel

include d hd hy hf hx in
theorem distinct (e : n.val = l.val+m.val) : Rep q n
    (matrix D F (q.χ m.val w / q.χ l.val w * τ D) (q.χ l.val w / q.χ m.val w * τ F)) ⁅y,x⁆ := by
  have a : y ∈ GlobalStep.piece T i r 0 l.val := by
    simp [GlobalStep.piece,GlobalMember.middle,l.property.1,l.property.2,hy.inside]
  have b : x ∈ GlobalStep.piece T i r 0 m.val := by
    simp [GlobalStep.piece,GlobalMember.middle,m.property.1,m.property.2,hx.inside]
  have g := GlobalBracket.local_bracket q.h.sections 0 0 _ _ a b
  rw [← e] at g
  refine ⟨?_,fun u => ?_⟩
  · simpa [GlobalStep.piece,GlobalMember.middle,n.property.1,n.property.2] using g
  rw [e]
  exact action q j u d f l hd hy m hf hx

variable (hz : Rep q l F x)

include d f hd hy hf hz in
theorem central (m : J r) : ⁅q.s m,⁅y,x⁆⁆ = 0 := by
  by_cases z : m.val = l.val
  · obtain rfl : m = l := Subtype.ext z
    rw [leibniz_lie,(WeightOuter.test q m hy.inside.1).mp hy.inside,
      (WeightOuter.test q m hz.inside.1).mp hz.inside,zero_lie,lie_zero,add_zero]
  let n : J r := ⟨m.val+l.val,SectionWeights.nz z,by rw [q.h.add,m.property.2,l.property.2,zero_add]⟩
  have g : m.val = n.val+l.val := by change m.val = m.val+l.val+l.val; rw [add_assoc,SectionWeights.twice,add_zero]
  have r₀ := edge q j d f l hd hy
  have s := edge q j d f l hf hz
  rw [leibniz_lie,r₀ m n rfl,s m n rfl,smul_lie,lie_smul,PencilJacobi.symm (k := k) y (q.s n),
    s n m g,r₀ n m g,smul_smul,smul_smul,show q.χ n.val w / q.χ l.val w * τ D * (q.χ m.val w / q.χ l.val w * τ F) =
      q.χ n.val w / q.χ l.val w * τ F * (q.χ m.val w / q.χ l.val w * τ D) by ring,PencilElimination.twice (k := k)]

include d hd hy hf hz in
theorem same : ∃ c : k, ⁅y,x⁆ = c • t ∧ matrix D F (τ D) (τ F) = c • (1 : End k E) := by
  have a := q.h.axis
  have b := q.h.tor
  have z := T.same_mem_H hy.inside.1 hz.inside.1
  let c := q.χ i ⁅y,x⁆
  refine ⟨c,sub_eq_zero.mp (WeightLabel.separate q a (Submodule.sub_mem _ z (Submodule.smul_mem _ c b)) ?_ ?_),?_⟩
  · rw [map_sub,map_smul,bit,a,smul_eq_mul,mul_one]; exact sub_self _
  · intro l'
    have g := central q j d f l hd hy hf hz l'
    rw [PencilJacobi.symm (k := k) (q.s l'),q.act _ z _ _ (q.high l').1.1] at g
    rw [map_sub,map_smul,bit,l'.property.2,smul_zero,sub_zero]
    exact (smul_eq_zero.mp g).resolve_right (nz q l')
  apply LinearMap.ext
  intro v
  have e := action q j v d f l hd hy l hf hz
  rw [SectionWeights.twice,zero_add,div_self (d.nz l),one_mul,one_mul,q.act _ z _ _ (wt q a v),← map_smul] at e
  exact q.inj i e.symm

end LieCharTwo.WeightEven
