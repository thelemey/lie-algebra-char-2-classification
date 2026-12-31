import LieCharTwo.GlobalDimensions
import LieCharTwo.EvenCentral

namespace LieCharTwo.EvenShift

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a : Index n} {r : Index n → k} {t x y : L} (h : Special T i r t)
  (u : J r) (ha : r a = 1)

include h ha in
theorem add : r (u.val+a) = 1 := by rw [h.add,u.property.2,ha,zero_add]

include h ha in
theorem high (b : x ∈ GlobalStab.line T i u.val) (c : y ∈ T.X a) :
    ⁅x,y⁆ ∈ K T (u.val+a) := by
  have g : x ∈ GlobalStep.piece T i r 2 u.val := by
    simp [GlobalStep.piece,GlobalMember.high,u.property.1,u.property.2,b]
  have f : y ∈ GlobalStep.piece T i r (-1) a := by simp [GlobalStep.piece,ha,c]
  have e := GlobalBracket.local_bracket h.sections 2 (-1) _ _ g f
  simpa [GlobalStep.piece,add h u ha] using e

include h ha in
theorem kill (b : x ∈ GlobalStab.line T i u.val) (c : y ∈ K T a) : ⁅x,y⁆ = 0 := by
  have g : x ∈ GlobalStep.piece T i r 2 u.val := by
    simp [GlobalStep.piece,GlobalMember.high,u.property.1,u.property.2,b]
  have f : y ∈ GlobalStep.piece T i r 1 a := by simp [GlobalStep.piece,ha,c]
  have e := GlobalBracket.local_bracket h.sections 2 1 _ _ g f
  simpa [GlobalStep.piece] using e

include h ha in
theorem stable (b : x ∈ K T u.val) (c : y ∈ K T a) : ⁅x,y⁆ ∈ K T (u.val+a) := by
  have e : x ∈ GlobalStab.plane T i u.val :=
    ⟨GlobalThin.sub _ _ b,fun _ m => EvenCentral.central h u.property.1 u.property.1 u.property.2 u.property.2 b m⟩
  have g : x ∈ GlobalStep.piece T i r 0 u.val := by
    simp [GlobalStep.piece,GlobalMember.middle,u.property.1,u.property.2,e]
  have f : y ∈ GlobalStep.piece T i r 1 a := by simp [GlobalStep.piece,ha,c]
  have z := GlobalBracket.local_bracket h.sections 0 1 _ _ g f
  simpa [GlobalStep.piece,add h u ha] using z

def M (T : Frame k L n) (r : Index n → k) : Submodule k L :=
  ⨆ j : {u // r u = 1}, K T j.val

theorem sub (T : Frame k L n) (ha : r a = 1) : K T a ≤ M T r :=
  le_iSup (fun j : {u // r u = 1} => K T j.val) ⟨a,ha⟩

theorem all {P : L → Prop} (m : x ∈ M T r) (zero : P 0)
    (sum : ∀ a b, P a → P b → P (a+b)) (step : ∀ j, r j = 1 → ∀ v ∈ K T j, P v) : P x := by
  refine Submodule.iSup_induction (fun j : {u // r u = 1} => K T j.val)
    (motive := P) m ?_ zero sum
  exact fun j => step _ j.property

include h in
theorem act (m : x ∈ M T r) : ⁅t,x⁆ = x := by
  refine all (P := fun z => ⁅t,z⁆ = z) m (lie_zero _) ?_ ?_
  · intro a b s t; rw [lie_add,s,t]
  intro j hj v hv
  rw [h.act _ _ (GlobalThin.sub _ _ hv),hj,one_smul]

include h in
theorem preserve (b : x ∈ K T u.val) (m : y ∈ M T r) : ⁅x,y⁆ ∈ M T r := by
  refine all (P := fun z => ⁅x,z⁆ ∈ M T r) m (by simp) ?_ ?_
  · intro a b s t; rw [lie_add]; exact Submodule.add_mem _ s t
  intro j hj v hv
  exact sub T (add h u hj) (stable h u hj b hv)

include h in
theorem positive : Nontrivial (M T r) := by
  have e := Submodule.finrank_mono (sub T h.axis)
  rw [(GlobalDimensions.odd h i h.axis).2] at e
  exact finrank_pos_iff.mp (by omega : 0 < finrank k (M T r))

end LieCharTwo.EvenShift
