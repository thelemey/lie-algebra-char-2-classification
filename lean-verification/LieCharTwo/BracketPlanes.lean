import LieCharTwo.SparsePairs

namespace LieCharTwo.BracketPlanes
open Module SparsePairs PackedEight
open PairMinor (F val val_times times)

abbrev Block := F → J → Row

def coefficient (g : Block) (p : F × F) (r : J) := PackedEight.get (g p.1 r) p.2.val

def Test (g : Block) (p q : F × F) (r s : J) : Prop :=
  coefficient g p r = 0 ∧ coefficient g p s ≠ 0 ∧ coefficient g q r ≠ 0

instance (g : Block) (p q : F × F) (r s : J) : Decidable (Test g p q r s) := by
  unfold Test; infer_instance

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

include hz in
theorem nonzero (x : F) (hx : x ≠ 0) : val z x ≠ 0 := by
  obtain ⟨y,h⟩ := (show ∀ x : F, x ≠ 0 → ∃ y, times x y = 1 by decide +kernel) x hx
  have t := val_times z hz x y
  rw [h] at t
  intro e
  rw [e,zero_mul] at t
  exact one_ne_zero (show (1 : k) = 0 from t)

def vector (g : Block) (p : F × F) (r : J) := val z (coefficient g p r)

include hz in
theorem lower (g : Block) {p q : F × F} {r s : J} (h : Test g p q r s) :
    2 ≤ finrank k (Submodule.span k (Set.range (vector z g))) := by
  let w : Fin 2 → J → k := ![vector z g p,vector z g q]
  have t : LinearIndependent k w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c e i
    rw [Fin.sum_univ_two] at e
    have a := congrFun e r
    change c 0 * val z (coefficient g p r) + c 1 * val z (coefficient g q r) = 0 at a
    rw [h.1,show val z 0 = 0 from rfl,mul_zero,zero_add] at a
    have b := (mul_eq_zero.mp a).resolve_right (nonzero z hz _ h.2.2)
    have d := congrFun e s
    change c 0 * val z (coefficient g p s) + c 1 * val z (coefficient g q s) = 0 at d
    rw [b,zero_mul,add_zero] at d
    fin_cases i
    · exact (mul_eq_zero.mp d).resolve_right (nonzero z hz _ h.2.1)
    exact b
  have u : Submodule.span k (Set.range w) ≤ Submodule.span k (Set.range (vector z g)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨p,rfl⟩
    exact ⟨q,rfl⟩
  simpa only [finrank_span_eq_card t,Fintype.card_fin] using Submodule.finrank_mono u

theorem upper (a : A) (g : Block) (h : ∀ i, gram (g i) a = (0,0,0)) :
    finrank k (Submodule.span k (Set.range (vector z g))) ≤ 2 := by
  let f : (J → k) →ₗ[k] k := ∑ r : J, if bit a r then LinearMap.proj r else 0
  have apply (x : J → k) : f x = ∑ r, if bit a r then x r else 0 := by
    unfold f
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro r _; split <;> rfl
  have all : LinearMap.range f = ⊤ := by
    obtain ⟨r,t⟩ := (show ∀ a : A, ∃ r, bit a r = true by decide +kernel) a
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨Pi.single r c,?_⟩
    rw [apply,Finset.sum_eq_single r]
    · simp [t]
    · intro s _ ne; simp [Pi.single_eq_of_ne ne]
    simp
  have sub : Submodule.span k (Set.range (vector z g)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change f (vector z g (i,j)) = 0
    rw [apply]
    have e := pairing z (g i) a j
    rw [h] at e
    exact e.symm.trans (by simp [PackedEight.get,PackedEight.code]; rfl)
  have d := f.finrank_range_add_finrank_ker
  rw [all,finrank_top,finrank_self,Module.finrank_pi,Fintype.card_fin] at d
  exact (Submodule.finrank_mono sub).trans (by omega)

variable {L : Type*} [LieRing L] [LieAlgebra k L]

include hz in
theorem dimension (a : A) (g : Block) (h : ∀ i, gram (g i) a = (0,0,0))
    {p q : F × F} {r s : J} (e : Test g p q r s)
    (t : J → L) (li : LinearIndependent k t) (v : F → L)
    (br : ∀ i j, ⁅v i,v j⁆ = ∑ r : J, vector z g (i,j) r • t r) :
    finrank k (Submodule.span k (Set.range fun u : F × F => ⁅v u.1,v u.2⁆)) = 2 := by
  let f : (J → k) →ₗ[k] L := ∑ r : J, (LinearMap.proj r).smulRight (t r)
  have eval (c : J → k) : f c = ∑ r, c r • t r := by
    simp [f,LinearMap.sum_apply]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    rw [eval] at hc
    exact funext (Fintype.linearIndependent_iff.mp li c hc)
  let U := Submodule.span k (Set.range (vector z g))
  have eq : (fun u : F × F => ⁅v u.1,v u.2⁆) = f ∘ vector z g := by
    funext u
    rw [Function.comp_apply,eval,br]
  rw [eq,Set.range_comp,← Submodule.map_span,← (U.equivMapOfInjective f inj).finrank_eq]
  exact le_antisymm (upper z a g h) (lower z hz g e)

end LieCharTwo.BracketPlanes
