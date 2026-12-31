import LieCharTwo.WeightTable
import LieCharTwo.Note216

namespace LieCharTwo.Note217

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading

def Recovered (q : Chart T i r t E) :=
  (∀ a, r a = 1 → (∀ x ∈ T.X a, ∃! u, x - q.V a u ∈ K T a) ∧
    ∀ j : J r, ∀ u, ⁅q.s j,q.V a u⁆ = q.Z (j.val+a) u ∧
      ⁅q.x j,q.Z a u⁆ - q.V (j.val+a) u ∈ K T (j.val+a)) ∧
  ∀ j : J r, ∃ f w, WeightTable.Table q j f w

theorem recover (q : Chart T i r t E) : Recovered q :=
  ⟨fun _ e => ⟨fun _ m => WeightShifts.coordinates q.h e q.toAtlas m,
    fun j u => ⟨q.up j _ e u,WeightShifts.down q.h j e q.toAtlas u⟩⟩,WeightTable.exists_table q⟩

theorem note [IsAlgClosed k] [LieAlgebra.IsSimple k L] (p : FullEight.Data T) (h : 3 < n)
    (u : SwitchRank.Uniform T 2) (ni : i ≠ 0) :
    ∃ (S : Frame k L n) (r : Index n → k) (t : L) (q : Chart S i r t (WeightReturn.W S r i)),
      Note216.Filter (⊤ : Submodule k L) (2^(n-1)) 0 (GlobalBracket.F S i r) ∧
      Note216.Filter (envelope k L).toSubmodule (2^(n-1)) (n-3) (GlobalEnvelope.E S i r) ∧ Recovered q := by
  obtain ⟨S,b,v,m,x,y⟩ := Note216.filtration p h u ni
  obtain ⟨q⟩ := WeightReading.make m
  exact ⟨S,b,v,q,x,y,recover q⟩

end LieCharTwo.Note217
