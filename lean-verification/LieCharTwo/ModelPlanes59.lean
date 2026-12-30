import LieCharTwo.ChartPlanes
import LieCharTwo.Original59
import LieCharTwo.ModelChart59
import LieCharTwo.TorusFrame

namespace LieCharTwo.ModelPlanes59

open Module SparseEight SparsePairs TorusChart Original59

variable {k : Type*} [Field k] [CharP k 2] (z : k) (hz : z^3 = z+1)

theorem old : letI := ModelLie59.ring z hz
    letI := ModelLie59.algebra z hz
    ∃ (b : Basis Idx k (I → k)) (h : TorusFrame.Action b),
      (∀ u, b u = (Pi.basisFun k I) (perm u)) ∧
      (TorusFrame.frame b h).Full 8 ∧ finrank k (TorusFrame.frame b h).H = 3 ∧
      (∀ a, finrank k (OddPolar.image ((TorusFrame.frame b h).X (TorusFrame.label a))) = 2) ∧
      ∀ a, (ChartPlanes.polar z b (odd a)).rank = 4 := by
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  let b := (Pi.basisFun k I).reindex Original59.order.symm
  have e (u : Idx) : b u = (Pi.basisFun k I) (perm u) := by
    unfold b
    rw [Basis.reindex_apply] <;> rfl
  have t (r : J) : tor b r = (Pi.basisFun k I) (Original59.diagonal r) := e (.inl r)
  have v (a : A) (i : PairMinor.F) : root b a i = (Pi.basisFun k I) (indices a i) := e (.inr (a,i))
  have h : TorusFrame.Action b := by
    constructor
    · intro i j
      rw [t,t,ModelLie59.basis z hz,Original59.commute,SparseEight.zero]
    · intro a i j
      rw [t,v,ModelLie59.basis z hz,Original59.action,SparsePairs.select,
        SparseEight.unit,Pi.basisFun_apply]
  have br (a : A) : ChartPlanes.Table z b a (original a) := by
    intro i j
    rw [v,v,ModelLie59.basis z hz,original_brackets,combination z hz]
    simp only [t,Pi.basisFun_apply,SparseEight.unit,BracketPlanes.vector,BracketPlanes.coefficient]
  refine ⟨b,h,e,TorusFrame.full b h,TorusFrame.dim b h,?_,?_⟩
  · intro a
    rw [TorusFrame.X]
    exact ChartPlanes.plane z hz b a _ (br a) (old_plane a) (old_minor a)
  · intro a
    exact ChartPlanes.four z hz b (odd a) _ (br _) (Original59.polar a)

theorem switched : letI := ModelLie59.ring z hz
    letI := ModelLie59.algebra z hz
    ∃ (b : Basis Idx k (I → k)) (h : Chart b),
      (∀ u, b u = vec z (out (assemble ModelTorus59.tor ModelTorus59.roots u))) ∧
      ∀ a, finrank k (OddPolar.image
        ((TorusFrame.frame b (TorusFrame.ofChart b h)).X (TorusFrame.label a))) = 2 := by
  letI := ModelLie59.ring z hz
  letI := ModelLie59.algebra z hz
  obtain ⟨b,h,e⟩ := ModelChart59.chart z hz
  refine ⟨b,h,e,fun a => ?_⟩
  rw [TorusFrame.X]
  refine ChartPlanes.plane z hz b a (ModelTorus59.inner a) ?_ (new_plane a) (new_minor a)
  intro i j
  simp only [tor,root,e,assemble,ModelLie59.bracket z hz,SparsePairs.bracket z hz,
    ModelTorus59.brackets,combination z hz,BracketPlanes.vector,BracketPlanes.coefficient]

end LieCharTwo.ModelPlanes59
