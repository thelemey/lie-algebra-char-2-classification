import LieCharTwo.FramePencil
import LieCharTwo.PencilLocal

namespace LieCharTwo.FullEight

open Module LinearMap CubicCriterion FanoDirections PencilTwist

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

section General
variable {n : ℕ} (T : Frame k L n)

structure Data (T : Frame k L n) where
  self : T.SelfCentralizing
  full : T.Full 8
  pairs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b)
  χ : Index n → L →ₗ[k] k
  sum : ∀ i j x, χ (i+j) x = χ i x + χ j x
  sep : ∀ x ∈ T.H, (∀ i, χ i x = 0) → x = 0
  act : ∀ x ∈ T.H, ∀ i, ∀ y ∈ T.X i, ⁅x,y⁆ = χ i x • y

theorem make [LieAlgebra.IsSimple k L] (s : T.SelfCentralizing) (d : T.Full 8)
    (r : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b)) : Nonempty (Data T) := by
  obtain ⟨χ,a,e,t⟩ := FrameDiagonal.all_characters T s
  exact ⟨⟨s,d,r,χ,a,e,t⟩⟩

variable {T} (p : Data T) {i j : Index n}

theorem Data.add (p : Data T) (x : L) (_ : x ∈ T.H) (i j : Index n) :
    p.χ (i+j) x = p.χ i x + p.χ j x := p.sum i j x

include p in
theorem diagonal {x y : L} (hx : x ∈ T.X i) (hy : y ∈ T.X i) :
    p.χ i ⁅x,y⁆ = 0 := by
  by_cases n : x = 0
  · rw [n,zero_lie,map_zero]
  have e := p.self _ (Frame.square_central hx)
  have scalar_action (D : LieDerivation k L L) (h : D ∈ Submodule.span k (Set.range T.op)) :
      ∃ c : k, ∀ w ∈ T.X i, D w = c • w := by
    induction h using Submodule.span_induction with
    | mem u hu => obtain ⟨a,rfl⟩ := hu; exact ⟨scalar k (i a),fun _ h => h a⟩
    | zero => exact ⟨0,fun _ _ => by simp⟩
    | add u v _ _ a b =>
      obtain ⟨c,h⟩ := a
      obtain ⟨d,g⟩ := b
      exact ⟨c+d,fun w m => by rw [LieDerivation.add_apply,h _ m,g _ m,add_smul]⟩
    | smul a u _ b =>
      obtain ⟨c,h⟩ := b
      exact ⟨a*c,fun w m => by rw [LieDerivation.smul_apply,h _ m,smul_smul]⟩
  obtain ⟨c,h⟩ := scalar_action _ e
  have t := h x hx
  rw [square_apply,ad_apply,ad_apply,lie_self,lie_zero] at t
  have g := h y hy
  rw [square_apply,ad_apply,ad_apply,(smul_eq_zero.mp t.symm).resolve_right n,zero_smul] at g
  have z := p.act _ (T.same_mem_H hx hy) _ _ hx
  rw [← lie_skew,g,neg_zero] at z
  exact (smul_eq_zero.mp z.symm).resolve_right n

include p in
theorem nonzero (n : i ≠ 0) : ∃ x ∈ T.X i, x ≠ 0 := by
  apply (Submodule.ne_bot_iff _).mp
  intro z
  have g := p.full.2 i n
  rw [Frame.mult,z,finrank_bot] at g
  contradiction

include p in
theorem witness (a : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) {x : L} (m : x ∈ T.X i) (n : x ≠ 0) :
    ∃ y ∈ T.X i, p.χ j ⁅x,y⁆ ≠ 0 := by
  obtain ⟨y,h,c,d,e⟩ := p.pairs i j a.1 a.2.1 a.2.2 x m n
  obtain ⟨v,u,g⟩ := nonzero p a.2.1
  refine ⟨y,h,fun z => ?_⟩
  have t := e v u
  rw [p.act _ (T.same_mem_H m h) _ _ u,z,zero_smul] at t
  exact smul_ne_zero d g t.symm

end General

section Three
variable {T : Frame k L 3} (p : Data T) {i j : I}

include p in
theorem detect (a : Pair i j) {x : L} (m : x ∈ T.X i) (n : x ≠ 0) :
    ∃ y ∈ T.X i, p.χ j ⁅x,y⁆ ≠ 0 := witness p a m n

include p in
theorem dual (a : Pair i j) : ∃ x ∈ T.H, p.χ i x = 0 ∧ p.χ j x = 1 := by
  obtain ⟨u,h,n⟩ := nonzero p a.1
  obtain ⟨v,g,d⟩ := detect p a h n
  exact ⟨_,T.H.smul_mem (p.χ j ⁅u,v⁆)⁻¹ (T.same_mem_H h g),
    by rw [map_smul,diagonal p h g,smul_zero],by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ d]⟩

def coords (i j : I) := ((p.χ i).comp T.H.subtype).prod ((p.χ j).comp T.H.subtype)

theorem surj (a : Pair i j) : Function.Surjective (coords p i j) := by
  obtain ⟨h,m,g,e⟩ := dual p a
  obtain ⟨t,n,u,v⟩ := dual p (PencilTwist.flip a)
  rintro ⟨x,y⟩
  refine ⟨⟨_,T.H.add_mem (T.H.smul_mem x n) (T.H.smul_mem y m)⟩,?_⟩
  change (p.χ i (x • t + y • h),p.χ j (x • t + y • h)) = _
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,g,e,u,v]
  simp

include p in
theorem dichotomy [FiniteDimensional k L] [LieAlgebra.IsSimple k L] :
    finrank k T.H = 2 ∧ finrank k L = 58 ∨ finrank k T.H = 3 ∧ finrank k L = 59 := by
  obtain ⟨i,n⟩ := exists_ne (0 : I)
  obtain ⟨j,a⟩ := PencilLocal.other _ n
  have y := LinearMap.finrank_le_finrank_of_surjective (coords p i j) (surj p a)
  have x := Submodule.finrank_mono (FrameDiagonal.toral T p.self)
  rw [← (T.H.equivMapOfInjective (ad k L) simple_ad_injective).finrank_eq,
    finrank_span_eq_card T.independent,Fintype.card_fin] at x
  have d := T.dim_full p.full
  simp only [Module.finrank_prod,finrank_self] at y
  omega

end Three
end LieCharTwo.FullEight
