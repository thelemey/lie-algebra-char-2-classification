import LieCharTwo.PlaneDouble

namespace LieCharTwo.PlaneScalar

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} (p : Data T) {i j : Index n}
  (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j)

open PlaneDouble

variable {P : End k L} (idP : ∀ x ∈ T.H, P x = x) (kill : ∀ x ∈ T.X i, P x = 0)
  (g : L →ₗ[k] k) (van : ∀ x ∈ J T i, g x = 0)

include idP kill van in
theorem adj : ProportionalForms.Adj (action T i j) (form (V T i j) (g.comp P)) := by
  intro x y z
  have t {u : L} (m : u ∈ T.H) : g (P ⁅(x : L),u⁆) = 0 := by
    have r := T.bracket_mem x.property m
    rw [add_zero] at r
    rw [kill _ r,map_zero]
  have r {u : L} (m : u ∈ T.X i) : g (P ⁅(x : L),u⁆) = 0 := by
    rw [idP _ (T.same_mem_H x.property m),van _ (SectionWeights.mem x.property m)]
  have w : g (P ⁅(x : L),⁅(y : L),(z : L)⁆⁆) = 0 := by
    obtain ⟨u,hu,v,hv,ey⟩ := Submodule.mem_sup.mp y.property
    obtain ⟨a,ha,b,hb,ez⟩ := Submodule.mem_sup.mp z.property
    have f := T.bracket_mem hu hb
    have l := T.bracket_mem hv ha
    rw [add_left_comm,SectionWeights.twice,add_zero] at f
    rw [add_assoc,SectionWeights.twice,add_zero] at l
    rw [← ey,← ez,add_lie u v,lie_add u,lie_add v]
    simp only [lie_add,map_add,t (T.same_mem_H hu ha),t (T.same_mem_H hv hb),r f,r l,add_zero]
  change g (P ⁅⁅(x : L),(y : L)⁆,(z : L)⁆) = g (P ⁅(y : L),⁅(x : L),(z : L)⁆⁆)
  rw [leibniz_lie,map_add,map_add] at w
  exact add_right_cancel (w.trans (PencilElimination.twice (k := k) _).symm)

variable [FiniteDimensional k L] [IsAlgClosed k]

include p a b c van in
theorem proportional : ∃ d : k, ∀ z ∈ J T j, g z = d * p.χ i z := by
  let B := form (T.X j) (p.χ i)
  have h : B.Nondegenerate := nd p b a c.symm
  let D := (B.toDual h).symm.toLinearMap.comp (form (T.X j) g)
  have e (x y : T.X j) : B (D x) y = g ⁅(x : L),(y : L)⁆ :=
    DFunLike.congr_fun ((B.toDual h).apply_symm_apply (form (T.X j) g x)) y
  letI : Nontrivial (T.X j) := finrank_pos_iff.mp
    (by change 0 < T.mult j; rw [p.full.2 j b]; decide : 0 < finrank k (T.X j))
  obtain ⟨d,r⟩ := Module.End.exists_eigenvalue D
  obtain ⟨y,hy,ny⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp r)
  have dy := Module.End.mem_eigenspace_iff.mp hy
  let l := g - d • p.χ i
  have w (x) (m : x ∈ J T i) : l x = 0 := by simp [l,van _ m,diag p i _ m]
  have n (v : L) (m : v ∈ T.X j) : l ⁅(y : L),v⁆ = 0 := by
    have s := e y ⟨v,m⟩
    rw [dy,map_smul,LinearMap.smul_apply,smul_eq_mul] at s
    exact sub_eq_zero.mpr s.symm
  obtain ⟨P,idP,kill⟩ := T.selector 0
  let C := form (V T i j) (l.comp P)
  have f : ProportionalForms.Adj (action T i j) C := adj idP (kill _ a) l w
  have stable (x : T.X i) (z : V T i j) (m : z ∈ ker C) : action T i j x z ∈ ker C := by
    apply mem_ker.mpr
    apply LinearMap.ext
    intro v
    rw [f x,mem_ker.mp m,LinearMap.zero_apply,LinearMap.zero_apply]
  have all : ker C = ⊤ := by
    apply (irreducible p a b c _ stable).resolve_left
    intro z
    let u : V T i j := ⟨y,Submodule.mem_sup_left y.property⟩
    have m : u ∈ ker C := by
      apply mem_ker.mpr
      apply LinearMap.ext
      intro v
      change l (P ⁅(y : L),(v : L)⁆) = 0
      obtain ⟨s,hs,t,ht,q⟩ := Submodule.mem_sup.mp v.property
      have g' := T.bracket_mem y.property ht
      rw [add_left_comm,SectionWeights.twice,add_zero] at g'
      rw [← q,lie_add,map_add,idP _ (T.same_mem_H y.property hs),kill _ a _ g',add_zero,n _ hs]
    rw [z,Submodule.mem_bot] at m
    have eq : (y : L) = 0 := congrArg (fun w : V T i j => (w : L)) m
    exact ny (Subtype.ext eq)
  refine ⟨d,fun z m => sub_eq_zero.mp (show l z = 0 from ?_)⟩
  suffices inc : J T j ≤ ker l from inc m
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,v,hv,rfl⟩
  have t : (⟨x,Submodule.mem_sup_left hx⟩ : V T i j) ∈ ker C := by rw [all]; trivial
  have q := LinearMap.congr_fun (mem_ker.mp t) (⟨v,Submodule.mem_sup_left hv⟩ : V T i j)
  change l (P ⁅x,v⁆) = 0 at q
  rw [idP _ (T.same_mem_H hx hv)] at q
  exact q

end LieCharTwo.PlaneScalar
