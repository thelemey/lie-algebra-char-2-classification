import LieCharTwo.RootTable
import LieCharTwo.Doubling
import LieCharTwo.RankIso

namespace LieCharTwo.Frame.Characters
open Module
variable {k L M : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [LieAlgebra.IsSimple k L] [FiniteDimensional k L]
  [LieRing M] [LieAlgebra k M] [LieAlgebra.IsSimple k M] [FiniteDimensional k M]
  {T : Frame k L 2} {S : Frame k M 2}

theorem common_layout {C : T.Characters} {D : S.Characters}
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {A : Hurwitz k V}
    (F : C.Layout A) (G : D.Layout A) {d : ℕ} (rank : HasRank k L 2) (rk : HasRank k M 2)
    (h : T.Full d) (g : S.Full d) (big : 1 < d) : Nonempty (L ≃ₗ⁅k⁆ M) := by
  obtain ⟨f,hf⟩ := F.equiv rank h big
  obtain ⟨e,he⟩ := G.equiv rk g big
  let p := f.symm.trans e
  have t (x : Tuple k V) : p (F.total x) = G.total x := by
    rw [← hf,← he,LinearEquiv.trans_apply,f.symm_apply_apply]
  have hom (x y : L) : p ⁅x,y⁆ = ⁅p x,p y⁆ := by
    obtain ⟨a,rfl⟩ := F.sur rank h big x
    obtain ⟨b,rfl⟩ := F.sur rank h big y
    rw [F.bracket rank h big,t,t,t,G.bracket rk g big]
  let u : L →ₗ⁅k⁆ M := ⟨p.toLinearMap,fun {_ _} => hom _ _⟩
  exact ⟨LieEquiv.ofBijective u p.bijective⟩

theorem unique_big (rank : HasRank k L 2) (rk : HasRank k M 2)
    (dim : finrank k L = finrank k M) (ne : finrank k L ≠ 3) : Nonempty (L ≃ₗ⁅k⁆ M) := by
  obtain ⟨T⟩ := rank.1
  obtain ⟨S⟩ := rk.1
  obtain ⟨d,hd,h⟩ := (T.note22 rank).2.1
  obtain ⟨e,g⟩ := S.rank_two_full rk
  have big : 1 < d := by
    have := h.1
    by_contra! a
    have b : d = 1 := by omega
    subst d; exact ne ((T.one_iff_three rank).mp h)
  have big' : 1 < e := by
    have := g.1
    by_contra! a
    have b : e = 1 := by omega
    subst e; exact ne (dim.trans ((S.one_iff_three rk).mp g))
  obtain ⟨dl,_,C,_⟩ := regular_big rank h big
  obtain ⟨dm,_,D,_⟩ := regular_big rk g big'
  have de : d = e := by omega
  subst e
  obtain ⟨A,⟨F⟩⟩ := C.layout rank h big
  obtain ⟨B,⟨G⟩⟩ := D.layout rk g big
  have a : finrank k (T.X iC) = d := h.2 _ (by decide)
  have b : finrank k (S.X iC) = d := g.2 _ (by decide)
  have m : finrank k (T.X iC) ∈ ({2,4,8} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd ⊢
    omega
  obtain ⟨H⟩ := Layout.pull (Hurwitz.unique A B (a.trans b.symm) m) G
  exact common_layout F H rank rk h g big

end LieCharTwo.Frame.Characters

namespace LieCharTwo.Targets
open Model

/-- Note 26. The four models up to ordinary Lie isomorphism, with all row invariants. -/
theorem rankTwo (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] : RankTwoList k := by
  apply rankTwo_of_unique
  intro X Y rank rk dim ne
  exact Frame.Characters.unique_big rank rk dim ne

end LieCharTwo.Targets
