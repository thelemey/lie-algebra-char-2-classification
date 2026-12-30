import LieCharTwo.RechartMark
import LieCharTwo.RechartBase
import LieCharTwo.RechartAvoid
import LieCharTwo.Note213

namespace LieCharTwo.RechartFamily

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilTwist PencilElimination
  PencilPropagation PencilLocal PencilCoordinates SpecialShift SpecialGrading SpecialPencil OddProducts

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

set_option maxHeartbeats 1000000


include s in
theorem realize (g : PencilLabels.Free i j l) (res : Note208.Result G h p) (dim : finrank k (W 0) = 3) :
    ∃ S : Set k, S.Finite ∧ ∀ z ∉ S, ∃ P : MarkedTable k L, P.z = z := by
  obtain ⟨S,f,u⟩ := RechartAvoid.generic h p g res
  let c := p.β j l / p.β i j
  refine ⟨(fun r => c+r) '' S,f.image _,fun z n => ?_⟩
  have t : z-c ∉ S := fun m => n ⟨z-c,m,by change c+(z-c) = z; abel⟩
  obtain ⟨v,b,w,a,d⟩ := u _ t
  have r := Rechart.regular h p s v res g.1 b w a
  obtain ⟨q⟩ := PencilNormal.exists_base (table (move b s) r)
  have f := RechartBase.all h p s v res g.1 b w r q
  obtain ⟨P,e⟩ := RechartMark.specialize r q (SpecialGrading.internal b s) (permute _ _ _ g).2.1 f
    ((iso b s 0).finrank_eq.symm.trans dim)
  refine ⟨P,?_⟩
  rw [e,(RechartBase.ratio h p s v res g.1 b w r q g).1,d]
  change c+(z-c) = z
  abel

include h s in
theorem cofinite (dim : finrank k (W 0) = 3) (gen : CentralGenerated.Generated W) :
    ∃ S : Set k, S.Finite ∧ ∀ z ∉ S, ∃ P : MarkedTable k L, P.z = z := by
  obtain ⟨Y,F,a,q,_,u,d,_,r⟩ := Note208.note G h s dim gen
  obtain ⟨i,hi⟩ := exists_ne (0 : I)
  obtain ⟨j,ij⟩ := PencilLocal.other _ hi
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  exact realize a q u g r d

include s h in
theorem unique {R : Type*} [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
    {V : I → Submodule k R} {H : Grading V} (a : Regular H) (u : DirectSum.IsInternal V)
    (dim : finrank k (W 0) = 3) (gen : CentralGenerated.Generated W)
    (dim' : finrank k (V 0) = 3) (gen' : CentralGenerated.Generated V) :
    Nonempty (L ≃ₗ⁅k⁆ R) := by
  obtain ⟨S,f,t⟩ := cofinite h s dim gen
  obtain ⟨B,g,v⟩ := cofinite a u dim' gen'
  obtain ⟨z,n⟩ : ∃ z, z ∉ S ∪ B := by
    by_contra! e
    exact Set.infinite_univ ((f.union g).subset (fun x _ => e x))
  obtain ⟨P,e⟩ := t z (fun m => n (Or.inl m))
  obtain ⟨Q,d⟩ := v z (fun m => n (Or.inr m))
  obtain ⟨U,_⟩ := Note213.note (OddRelations.perfect G h s gen) (e.trans d.symm)
  exact ⟨U⟩

end LieCharTwo.RechartFamily
