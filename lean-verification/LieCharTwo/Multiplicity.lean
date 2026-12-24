import LieCharTwo.Switch
import LieCharTwo.Models

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a : Index 2} {x y : L} {V : Submodule k L}
  {D B : LieDerivation k L L}

/-- A maximal proper subspace of X_a invariant under its homogeneous squares. -/
structure RootMax (T : Frame k L 2) (a : Index 2) (V : Submodule k L) : Prop
    extends T.RootStable a V where
  proper : V < T.X a
  maximal : ∀ W, T.RootStable a W → V < W → W = T.X a

variable [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L]

omit [IsAlgClosed k] in
theorem root_max (T : Frame k L 2) (ha : a ≠ 0) : ∃ V, T.RootMax a V := by
  classical
  let P (n : ℕ) := ∃ V, T.RootStable a V ∧ V < T.X a ∧ finrank k L - finrank k V = n
  have ex : ∃ n, P n := ⟨_,⊥,⟨bot_le,by simp⟩,bot_lt_iff_ne_bot.mpr (T.rank_two_support a ha),rfl⟩
  obtain ⟨V,s,lt,dim⟩ := Nat.find_spec ex
  refine ⟨V,s,lt,?_⟩
  intro W w g
  by_contra ne
  have le : Nat.find ex ≤ finrank k L - finrank k W :=
    Nat.find_min' ex ⟨W,w,lt_of_le_of_ne w.sub ne,rfl⟩
  have t := Submodule.finrank_lt_finrank_of_lt g
  have u := Submodule.finrank_le W
  omega

omit [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L] in
theorem preserve (h : D ∈ T.C) (hx : x ∈ T.X a) : D x ∈ T.X a := by
  intro i
  have e := DFunLike.congr_fun (h.2 i) x
  rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at e
  rw [sub_eq_zero.mp e,hx i,map_smul]

/-- The restriction of the stabilizer to one weight space. -/
def actOn (T : Frame k L 2) (a : Index 2) (V : Submodule k L) :
    T.steady V →ₗ[k] End k (T.X a) where
  toFun D := D.val.toLinearMap.restrict (fun _ hx => preserve D.2.1 hx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LieAlgebra.IsSimple k L] in
theorem shifted_nil (rank : HasRank k L 2) (ha : a ≠ 0)
    (ne : T.X a ≠ ⊥) (D : T.steady V) :
    ∃ c : k, IsNilpotent (T.actOn a V D - c • LinearMap.id) := by
  have : Nontrivial (T.X a) := Submodule.nontrivial_iff_ne_bot.mpr ne
  let A := T.actOn a V D
  obtain ⟨c,hc⟩ := End.exists_eigenvalue A
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  refine ⟨c,nil_of_spectrum _ ?_⟩
  intro x nx d e
  have g : A x = (d+c) • x := by
    change A x - c • x = _ at e
    rw [add_smul,← sub_eq_iff_eq_add]; exact e
  have z := single rank D.2.1 ha x.2 v.2 (fun t => nx (Subtype.ext t))
    (fun t => hv.2 (Subtype.ext t)) (show D.val x = (d+c) • x.val from congrArg Subtype.val g)
    (show D.val v = c • v.val from congrArg Subtype.val hv.apply_eq_smul)
  exact add_eq_right.mp z

/-- Scalar action on X_a modulo V, expressed on representatives. -/
def scalarsMod (T : Frame k L 2) (a : Index 2) (V : Submodule k L) :
    Submodule k (End k (T.X a)) where
  carrier := {A | ∃ c : k, ∀ x : T.X a, (A x).val - c • x.val ∈ V}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro A B ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c+d,fun x => ?_⟩
    change (A x).val + (B x).val - _ ∈ V
    rw [add_smul,add_sub_add_comm]; exact V.add_mem (hc x) (hd x)
  smul_mem' := by
    rintro r A ⟨c,hc⟩
    refine ⟨r*c,fun x => ?_⟩
    change r • (A x).val - _ ∈ V
    rw [mul_smul,← smul_sub]; exact V.smul_mem r (hc x)

omit [LieAlgebra.IsSimple k L] in
/-- Schur's argument on the simple quotient. The shifted operator is nilpotent,
so its kernel modulo V is strictly larger than V. -/
theorem RootMax.scalar (m : T.RootMax a V) (rank : HasRank k L 2) (ha : a ≠ 0)
    (E : T.steady V) (comm : ∀ x ∈ T.X a, ∀ z ∈ T.X a,
      ⁅E.val,square (ad k L x)⁆ z ∈ V) : T.actOn a V E ∈ T.scalarsMod a V := by
  obtain ⟨c,n,hn⟩ := shifted_nil rank ha (ne_bot_of_gt m.proper) E
  let N := E.val.toLinearMap - c • (LinearMap.id : End k L)
  let W := T.X a ⊓ V.comap N
  have st : T.RootStable a W := by
    refine ⟨inf_le_left,?_⟩
    intro x hx z hz
    let F := square (ad k L x)
    refine ⟨preserve (square_central hx) hz.1,?_⟩
    have e : N (F z) = ⁅E.val,F⁆ z + F (N z) := by
      change E.val (F z) - c • F z = _ + F (E.val z - c • z)
      rw [LieDerivation.lie_apply,map_sub,map_smul]; abel
    change N (F z) ∈ V
    rw [e]; exact V.add_mem (comm x hx z hz.1) (m.sq x hx _ hz.2)
  have le : V ≤ W := fun x hx => ⟨m.sub hx,V.sub_mem (E.2.2 _ hx) (V.smul_mem c hx)⟩
  have lt : V < W := by
    apply lt_of_le_not_ge le
    intro no
    let A := T.actOn a V E - c • LinearMap.id
    have drop (i : ℕ) (x : T.X a) (g : ((A^i) x).val ∈ V) : x.val ∈ V := by
      induction i with
      | zero => rw [pow_zero] at g; exact g
      | succ i ih =>
        apply ih
        apply no; refine ⟨((A^i) x).2,?_⟩
        rw [pow_succ',mul_apply_eq_comp] at g; exact g
    apply m.proper.not_ge
    intro x hx
    exact drop n ⟨x,hx⟩ (by rw [show A^n = 0 from hn]; simp)
  have eq := m.maximal W st lt
  exact ⟨c,fun x => (show x.val ∈ W from eq.symm ▸ x.2).2⟩

/-- A scalar commutator with a homogeneous square must act by zero on the quotient. -/
theorem RootStable.vanish (s : T.RootStable a V) (rank : HasRank k L 2) (ha : a ≠ 0)
    (E : T.steady V) (hx : x ∈ T.X a) {c : k}
    (sc : ∀ z ∈ T.X a, ⁅E.val,square (ad k L x)⁆ z - c • z ∈ V) :
    ∀ z ∈ T.X a, ⁅E.val,square (ad k L x)⁆ z ∈ V := by
  by_cases zero : c = 0
  · intro z hz; simpa [zero] using sc z hz
  let y := c⁻¹ • E.val x
  have hy : y ∈ T.X a := (T.X a).smul_mem _ (preserve E.2.1 hx)
  have unit (z : L) (hz : z ∈ T.X a) : ⁅⁅x,y⁆,z⁆ - z ∈ V := by
    have g := V.smul_mem c⁻¹ (sc z hz)
    rw [smul_sub,inv_smul_smul₀ zero,swap_lie k E.val,square_bracket,
      swap_lie k (ad k L x) E.val,bracket_ad,bracket_ad,ad_apply,ad_apply] at g
    unfold y; rw [lie_smul,smul_lie]; exact g
  have xv : x ∈ V := by
    apply s.no_pair rank ha hx hy
    · rw [swap_lie k x ⁅x,y⁆]; exact unit x hx
    · rw [swap_lie k y x,swap_lie k y ⁅x,y⁆]; exact unit y hy
  have zeroSq (w : L) (hw : w ∈ T.X a) : square (ad k L x) w ∈ V := by
    rw [square_apply,ad_apply,ad_apply,swap_lie k x ⁅x,w⁆,← ad_apply (k := k)]
    exact (s.polar hx hw).2 x xv
  intro z hz
  rw [LieDerivation.lie_apply]
  exact V.sub_mem (E.2.2 _ (zeroSq z hz)) (zeroSq _ (preserve E.2.1 hz))

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

omit [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L] in
theorem actOn_lie (a : Index 2) (E F : T.steady V) :
    T.actOn a V ⟨⁅E.val,F.val⁆,steady_lie E.2 F.2⟩ = ⁅T.actOn a V E,T.actOn a V F⁆ := by
  ext x
  change ⁅E.val,F.val⁆ x = E.val (F.val x) - F.val (E.val x)
  rw [LieDerivation.lie_apply]

omit [LieAlgebra.IsSimple k L] in
theorem strict_commutators (rank : HasRank k L 2) (ha : a ≠ 0) (ne : T.X a ≠ ⊥) (V : Submodule k L) :
    StrictFamily (fun D : T.steady V => LieAlgebra.ad k (End k (T.X a)) (T.actOn a V D)) := by
  let M := T.actOn a V
  apply engel_strict
  · exact ⟨0,by rw [map_zero,map_zero]⟩
  · exact fun E F => ⟨E+F,by rw [map_add,map_add]⟩
  · exact fun c E => ⟨c • E,by rw [map_smul,map_smul]⟩
  · exact fun E F => ⟨⟨⁅E.val,F.val⁆,steady_lie E.2 F.2⟩,by rw [actOn_lie,LieHom.map_lie]⟩
  intro D
  obtain ⟨c,n⟩ := shifted_nil rank ha ne D
  have e : LieAlgebra.ad k (End k (T.X a)) (M D - c • LinearMap.id) = LieAlgebra.ad k _ (M D) := by
    apply LinearMap.ext
    intro B
    have g : ⁅(LinearMap.id : End k (T.X a)),B⁆ = 0 := sub_self B
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      LieAlgebra.ad_apply _ _ LinearMap.id,g,smul_zero,sub_zero]
  rw [← e]; exact LieAlgebra.ad_nilpotent_of_nilpotent n

/-- All operators of the stabilizer act as scalars on a simple quotient. -/
theorem RootMax.all_scalar (m : T.RootMax a V) (rank : HasRank k L 2) (ha : a ≠ 0) :
    range (T.actOn a V) ≤ T.scalarsMod a V := by
  by_contra fail
  have st := strict_commutators rank ha (ne_bot_of_gt m.proper) V
  have closed (E : T.steady V) (B) (hb : B ∈ range (T.actOn a V)) :
      LieAlgebra.ad k _ (T.actOn a V E) B ∈ range (T.actOn a V) := by
    obtain ⟨F,rfl⟩ := hb
    exact ⟨_,actOn_lie a E F⟩
  obtain ⟨_,⟨E,rfl⟩,bad,comm⟩ := st.step closed fail
  apply bad
  apply m.scalar rank ha E
  intro x hx
  let F : T.steady V := ⟨_,m.own hx⟩
  obtain ⟨c,hc⟩ := comm F
  apply m.vanish rank ha E hx (c := c)
  intro z hz
  rw [swap_lie k E.val]
  have g := hc ⟨z,hz⟩
  rw [LieAlgebra.ad_apply,← actOn_lie] at g
  exact g

/-- Each square kills its own generator. Generators in V are handled by polarization. -/
theorem RootMax.drop (m : T.RootMax a V) (rank : HasRank k L 2) (ha : a ≠ 0)
    (hx : x ∈ T.X a) (hy : y ∈ T.X a) : square (ad k L x) y ∈ V := by
  by_cases xv : x ∈ V
  · rw [square_apply,ad_apply,ad_apply,swap_lie k x ⁅x,y⁆,← ad_apply (k := k)]
    exact (m.polar hx hy).2 x xv
  let E : T.steady V := ⟨_,m.own hx⟩
  obtain ⟨c,hc⟩ := m.all_scalar rank ha (show T.actOn a V E ∈ range (T.actOn a V) from ⟨_,rfl⟩)
  have g (v : L) (hv : v ∈ T.X a) : square (ad k L x) v - c • v ∈ V := hc ⟨v,hv⟩
  have z : c = 0 := by
    by_contra ne
    have t := g x hx
    simp only [square_apply,ad_apply,lie_self,lie_zero,zero_sub,Submodule.neg_mem_iff] at t
    exact xv (by simpa only [inv_smul_smul₀ ne] using V.smul_mem c⁻¹ t)
  simpa only [z,zero_smul,sub_zero] using g y hy

theorem RootMax.bracket_drop (m : T.RootMax a V) (rank : HasRank k L 2) (ha : a ≠ 0)
    {t : L} (ht : t ∈ T.J a) (hy : y ∈ T.X a) : ⁅t,y⁆ ∈ V := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨u,hu,v,hv,rfl⟩ := ht
    have g := m.drop rank ha ((T.X a).add_mem hu hv) hy
    rw [sq_ad,LieDerivation.add_apply,LieDerivation.add_apply,ad_apply] at g
    exact (V.add_mem_iff_right (V.add_mem (m.drop rank ha hu hy) (m.drop rank ha hv hy))).mp g
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact V.add_mem hu hv
  | smul c u _ hu => rw [smul_lie]; exact V.smul_mem _ hu

/-- Note 03 §1, the rank-two input, directly from maximality. -/
theorem singular_sections (T : Frame k L 2) (rank : HasRank k L 2) : T.SingularSections := by
  intro a ha t ht
  obtain ⟨V,m⟩ := T.root_max ha
  by_contra! no
  let A := T.move (a := 0) (b := a) ⟨t,(T.normal a).1 ht⟩ (zero_add a)
  have onto : Function.Surjective A := by
    apply LinearMap.injective_iff_surjective.mp
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    apply no _ x.2 (fun e => ne (Subtype.ext e))
    rw [← ad_apply (k := k)]; exact congrArg Subtype.val hx
  apply m.proper.not_ge
  intro y hy
  obtain ⟨v,hv⟩ := onto ⟨y,hy⟩
  have e : ad k L t v = y := congrArg Subtype.val hv
  rw [← e,ad_apply]; exact m.bracket_drop rank ha ht v.2

/-- All three nonzero weights of every maximal frame of absolute rank two
have the same multiplicity. No condition on the centralizer remains. -/
theorem rank_two_uniform (T : Frame k L 2) (rank : HasRank k L 2) : T.Uniform :=
  uniform_of_sections rank fun _ => T.singular_sections rank

/-- Numerical part of Note 22 for any frame with active zero weight space. -/
theorem note22_active (rank : HasRank k L 2) (act : T.Active) :
    T.Uniform ∧ (∀ d, T.Full d → Even d ∧ 2^(d/2) ∣ 2*d) ∧
    (∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d) ∧ ∀ i, T.op i ∈ range (ad k L) :=
  numeric_active rank (T.singular_sections rank) act

/-- A single inner toral basis element suffices. -/
theorem note22_inner (rank : HasRank k L 2) {i : Fin 2} (hi : T.op i ∈ range (ad k L)) :
    T.Uniform ∧ (∀ d, T.Full d → Even d ∧ 2^(d/2) ∣ 2*d) ∧
    (∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d) ∧ ∀ j, T.op j ∈ range (ad k L) :=
  note22_active rank (active_of_inner hi)

/-- In particular, if L is restricted, every maximal torus satisfies the bound. -/
theorem note22_restricted (T : Frame k L 2) (rank : HasRank k L 2)
    (h : (envelope k L).toSubmodule = range (ad k L)) :
    (∀ d, T.Full d → Even d ∧ 2^(d/2) ∣ 2*d) ∧ ∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d := by
  have hi : T.op 0 ∈ range (ad k L) := by rw [← h]; exact T.inside 0
  obtain ⟨_,flag,bound,_⟩ := note22_inner rank hi
  exact ⟨flag,bound⟩

end LieCharTwo.Frame
namespace LieCharTwo.Targets
open Module Model
universe u
variable (k : Type u) [Field k] [CharP k 2] [IsAlgClosed k]

include k

/-- 03 §1. The conclusion now holds independently of activity. -/
theorem rankTwoSections (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) :
    T.SingularSections := T.singular_sections h

/-- 07 in absolute toral rank two. -/
theorem rankTwoUniform (A : Model k) (h : A.rank 2) (T : Frame k A.V 2) : T.Uniform :=
  T.rank_two_uniform h

end LieCharTwo.Targets
