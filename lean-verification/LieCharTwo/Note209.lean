import LieCharTwo.SpecialPoint
import LieCharTwo.SpecialFactor
import LieCharTwo.PlaneRegular

namespace LieCharTwo.Note209

open Module FanoDirections PencilTable PencilSwitch PencilTwist SpecialSizes SpecialIdeal

variable {k L : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i : I} {N : ∀ j, End k (W j)}
  {d : I → I → k} {t : L}

def Outside (t : L) (j l : I) : Prop :=
  (form W G.χ j l).Nondegenerate ∧
  ∃ (r : I) (v : L), PlaneSection.Axis G r j l v ∧ G.sqr v = v ∧
    finrank k ((central k v) ⧸ PlaneRegular.axis k v) = 26 ∧
    LieAlgebra.IsSimple k ((central k v) ⧸ PlaneRegular.axis k v) ∧
    Nonempty (((central k v) ⧸ PlaneRegular.axis k v) ≃ₗ⁅k⁆ Sp8.Q k) ∧
    v ≠ t

theorem outside (p : SpecialForms.Data G i N d t) (s : DirectSum.IsInternal W)
    (h : finrank k (W 0) = 3) {j l : I} (jl : Pair j l) (ne : ¬ (G.χ j t = 0 ∧ G.χ l t = 0)) :
    Outside G t j l := by
  obtain ⟨r,v,a,e,b,⟨q⟩⟩ := PlaneRegular.outside G s h p jl ne
  refine ⟨SpecialForms.regular G p jl ne,r,v,a,e,b,PlaneModel.simple q,PlaneRecognition.large q b,?_⟩
  rintro rfl
  exact ne ⟨a.a,a.b⟩

/-- All conclusions use the same torus, ideal, and operators on the original Lie algebra. -/
structure Result (i : I) (N : ∀ j, End k (W j)) (d : I → I → k) (t : L) : Prop where
  internal : DirectSum.IsInternal W
  tor : finrank k (W 0) = 3
  data : SpecialForms.Data G i N d t
  rule : ∀ {a b c : I} (e : a+b = c) (x : W a) (y : W b),
    N c (SpecialRanks.mul G e x y) = SpecialRanks.mul G e (N a x) y + SpecialRanks.mul G e x (N b y)
  rank : finrank k (LinearMap.range (N i)) = 4
  singular : ∀ x ∈ LinearMap.range (N i), G.sqr x = 0
  split : IsCompl (eig t (0 : k)) (eig t (1 : k))
  even : finrank k (central k t) = 27
  odd : finrank k (eig t (1 : k)) = 32
  dim : finrank k (ideal G data internal) = 19
  nil : LieModule.IsNilpotent (ideal G data internal) (ideal G data internal)
  radical : LieAlgebra.radical k (central k t) = ideal G data internal
  quotient : Nonempty (((central k t) ⧸ ideal G data internal) ≃ₗ⁅k⁆ PSL.G k 0)
  drop : ∀ j l, Pair j l → G.χ j t = 0 → G.χ l t = 0 →
    finrank k (LinearMap.range (form W G.χ j l)) = 2
  other : ∀ j l, Pair j l → ¬ (G.χ j t = 0 ∧ G.χ l t = 0) → Outside G t j l

theorem note (h : Regular G) (s : DirectSum.IsInternal W) (dim : finrank k (W 0) = 3)
    (gen : CentralGenerated.Generated W) (hi : i ≠ 0) :
    ∃ (V : I → Submodule k L) (U : Grading V) (N : ∀ j, End k (V j)) (d : I → I → k) (t : L),
      U.sqr = G.sqr ∧ Result U i N d t := by
  obtain ⟨V,U,N,d,t,e,u,m,p,rule,r,z⟩ := SpecialPoint.exists_rule h s hi dim gen
  obtain ⟨a,b,c⟩ := sizes U u m p.torus
  exact ⟨V,U,N,d,t,e,u,m,p,@rule,r,z,a,b,c,ideal_dim U p u,SpecialNil.nil U p u,SpecialFactor.radical U p u m,
    SpecialFactor.sl_three U p u m,fun _ _ jl x y => (SpecialForms.ranks U p jl x y).1,
    fun _ _ jl ne => outside U p u m jl ne⟩

end LieCharTwo.Note209
