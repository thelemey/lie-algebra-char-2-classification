import LieCharTwo.FrameDiagonal
import LieCharTwo.CubicCriterion
import LieCharTwo.PencilSwitch

namespace LieCharTwo.FramePencil

open Module LinearMap FrameDiagonal PencilSwitch CubicCriterion

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  (T : Frame k L 3) (self : T.SelfCentralizing) (d : finrank k T.H = 3) (full : T.Full 8)
  (pairs : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → RegularPair (T.X a) (T.X b))

include pairs in
theorem regular (G : Grading T.X) : Regular G := by
  intro i j ij
  constructor <;> intro x f
  all_goals
    by_contra n
    have nx : (x : L) ≠ 0 := fun e => n (Subtype.ext e)
    obtain ⟨y,hy,c,nc,g⟩ := pairs i j ij.1 ij.2.1 ij.2.2 x x.property nx
    have b : G.χ j ⁅(x : L),y⁆ = 0 := by
      first | exact f ⟨y,hy⟩ | rw [← lie_skew,map_neg,neg_eq_zero]; exact f ⟨y,hy⟩
    have t := G.close i i x x.property y hy
    rw [show i+i = 0 from (show ∀ l : Index 3, l+l = 0 by decide) i] at t
    obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff (T.X j)).mp (by
      intro e; have u := G.dim j ij.2.1; rw [e,finrank_bot] at u; omega)
    have e := g v hv
    rw [G.act _ t j v hv,b,zero_smul] at e
    exact smul_ne_zero nc nv e.symm

variable [FiniteDimensional k L] [LieAlgebra.IsSimple k L]

include self d in
theorem central (D : LieDerivation k L L) (h : D ∈ T.C) : D ∈ T.H.map (ad k L) := by
  rw [onto T self d]; exact self D h

include self d full in
theorem grading (inner : (envelope k L).toSubmodule = range (ad k L)) : Nonempty (Grading T.X) := by
  have sq (x : L) : ∃ y : L, ad k L y = square (ad k L x) := by
    change square (ad k L x) ∈ range (ad k L)
    rw [← inner]; exact square_mem (ad_mem x)
  choose q hq using sq
  obtain ⟨χ,add,sep,act⟩ := characters T self
  refine ⟨χ,q,?_,?_,?_,full.2,fun _ _ _ a _ b => T.bracket_mem a b,?_,add,sep,act⟩
  · intro x y
    apply simple_ad_injective (k := k)
    rw [hq,map_add,map_add,map_add,hq,hq]
    apply LieDerivation.ext
    intro w
    simp only [LieDerivation.add_apply,square_apply,ad_apply,lie_add]
    rw [leibniz_lie x y w]
    have e := double_zero k ⁅y,⁅x,w⁆⁆
    calc
      _ = ⁅x,⁅x,w⁆⁆ + ⁅y,⁅y,w⁆⁆ + ⁅⁅x,y⁆,w⁆ + (⁅y,⁅x,w⁆⁆ + ⁅y,⁅x,w⁆⁆) := by ac_rfl
      _ = _ := by rw [e,add_zero]
  · intro c x; apply simple_ad_injective (k := k)
    rw [hq,map_smul,map_smul,hq,Frame.sq_smul,pow_two]
  · intro x y; rw [← ad_apply (k := k),hq,square_apply,ad_apply,ad_apply]
  · intro i x hx
    obtain ⟨y,hy,e⟩ := central T self d _ (Frame.square_central hx)
    rw [← simple_ad_injective (e.trans (hq x).symm)]
    exact hy

end LieCharTwo.FramePencil
