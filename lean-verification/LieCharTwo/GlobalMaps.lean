import LieCharTwo.GlobalSection

namespace LieCharTwo.GlobalMaps

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

def elem (m : x ∈ T.X (U j)) : d.W j := ⟨d.f x,GlobalSection.mem d m⟩

structure Maps (d : Local T i r U Q) (j : I) (V : Submodule k L) (A : Submodule k (d.W j)) : Prop where
  sub : V ≤ T.X (U j)
  test : ∀ {x : L} (m : x ∈ T.X (U j)), x ∈ V ↔ elem d m ∈ A

variable {V : Submodule k L} {A : Submodule k (d.W j)} (a : Maps d j V A)

include a in
theorem lift {y : d.W j} (m : y ∈ A) : ∃ x ∈ V, d.f x = y := by
  obtain ⟨x,h,e⟩ := GlobalSection.lift d y.property
  have t : elem d h = y := Subtype.ext e
  exact ⟨x,(a.test h).mpr (t.symm ▸ m),e⟩

include a in
theorem rank : finrank k V = finrank k A := by
  have e : V.map d.f = A.map (d.W j).subtype := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨_,(a.test (a.sub h)).mp h,rfl⟩
    rintro ⟨y,m,rfl⟩
    exact lift d a m
  rw [← GlobalSection.rank d (a.sub.trans (d.sub j)),e]
  exact (A.equivMapOfInjective _ (d.W j).subtype_injective).finrank_eq.symm

include a in
theorem member {y : d.W j} (m : x ∈ d.alg) (e : d.f x = (y : Q)) : x ∈ V ↔ y ∈ A := by
  constructor
  · intro l
    have q : elem d (a.sub l) = y := Subtype.ext e
    rw [← q]; exact (a.test (a.sub l)).mp l
  intro l
  obtain ⟨z,t,u⟩ := lift d a l
  exact d.eq (d.sub _ (a.sub t)) m (u.trans e.symm) ▸ t

theorem thin (m : x ∈ T.X (U j)) : Thin (T.X (U j)) x ↔ Thin (d.W j) (d.f x) := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨d.f v,fun y l => ?_⟩
    obtain ⟨z,u,rfl⟩ := GlobalSection.lift d l
    obtain ⟨s,e⟩ := h _ u
    exact ⟨s,by rw [← d.lie _ (d.sub _ m) _ (d.sub _ u),e,map_smul]⟩
  rintro ⟨w,h⟩
  obtain ⟨v,n,rfl⟩ := d.onto w
  refine ⟨v,fun y l => ?_⟩
  obtain ⟨s,e⟩ := h _ (GlobalSection.mem d l)
  exact ⟨s,d.eq (d.alg.lie_mem (d.sub _ m) (d.sub _ l)) (d.alg.smul_mem _ n)
    (by rw [d.lie _ (d.sub _ m) _ (d.sub _ l),e,map_smul])⟩

end LieCharTwo.GlobalMaps
