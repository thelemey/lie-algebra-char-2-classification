import LieCharTwo.Inactive

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {n : ℕ} {S : Frame k L n} {T : Frame k L 2}

/-- The centralizer in the minimal envelope is spanned by the toral basis. -/
def SelfCentralizing (S : Frame k L n) : Prop :=
  ∀ D ∈ S.C, D ∈ Submodule.span k (Set.range S.op)

theorem SelfCentralizing.abelian (h : S.SelfCentralizing) :
    ∀ D ∈ S.C, ∀ B ∈ S.C, ⁅D,B⁆ = 0 := by
  intro D hD B hB
  have mem := h D hD
  clear hD
  induction mem using Submodule.span_induction with
  | mem u hu => obtain ⟨i,rfl⟩ := hu; exact hB.2 i
  | zero => exact zero_lie _
  | add u v _ _ hu hv => rw [add_lie,hu,hv,add_zero]
  | smul s u _ hu => rw [smul_lie,hu,smul_zero]

/-- A homogeneous square lies in the centralizer. -/
theorem square_central {a : Index n} {x : L} (hx : x ∈ S.X a) : square (ad k L x) ∈ S.C :=
  ⟨square_mem (ad_mem x),fun i => by rw [← lie_skew,square_ad_centralizes hx i,neg_zero]⟩

/-- Centralizer containment is sufficient for restrictedness in every rank. -/
theorem restricted_of_central (h : ∀ D ∈ S.C, D ∈ range (ad k L)) :
    (envelope k L).toSubmodule = range (ad k L) := by
  let I := range (ad k L)
  have sq (x : L) : square (ad k L x) ∈ I := by
    have hx : x ∈ ⨆ b, S.X b := by rw [S.span_weights]; trivial
    refine Submodule.iSup_induction S.X (motive := fun z => square (ad k L z) ∈ I)
      hx (fun b z hz => h _ (square_central hz)) ?_ ?_
    · have e : square (ad k L 0) = 0 := by ext v; simp
      rw [e]; exact I.zero_mem
    intro u v hu hv
    have e : square (ad k L (u+v)) = square (ad k L u) + square (ad k L v) + ad k L ⁅u,v⁆ := by
      ext w
      simp only [LieDerivation.add_apply,square_apply,ad_apply,add_lie,lie_add]
      rw [leibniz_lie u v w]
      have g := double_zero k ⁅v,⁅u,w⁆⁆
      calc
        _ = ⁅u,⁅u,w⁆⁆ + ⁅v,⁅v,w⁆⁆ + ⁅⁅u,v⁆,w⁆ + (⁅v,⁅u,w⁆⁆ + ⁅v,⁅u,w⁆⁆) := by ac_rfl
        _ = _ := by rw [g,add_zero]
    rw [e]; exact I.add_mem (I.add_mem hu hv) ⟨_,rfl⟩
  apply le_antisymm
  · intro D hD
    change Generated D at hD
    induction hD with
    | base x => exact ⟨_,rfl⟩
    | add _ _ u v => exact I.add_mem u v
    | smul r _ u => exact I.smul_mem r u
    | bracket _ _ _ v => exact bracket_inner _ v
    | sq _ u => obtain ⟨x,rfl⟩ := u; exact sq x
  · rintro D ⟨x,rfl⟩; exact ad_mem x

variable [LieAlgebra.IsSimple k L]

/-- For a self-centralizing torus the whole zero space cannot act nilpotently
unless it vanishes. No switching or rank-one theorem is used. -/
theorem SelfCentralizing.active (h : T.SelfCentralizing) (hz : T.H ≠ ⊥) : T.Active := by
  obtain ⟨t,ht,nt⟩ := (Submodule.ne_bot_iff _).mp hz
  have mem := h _ (ad_central ht)
  by_contra no
  apply nt; apply simple_ad_injective (k := k); rw [map_zero]
  apply T.detect
  intro a x hx
  by_cases nx : x = 0
  · rw [nx,map_zero]
  have eval (D : LieDerivation k L L) (hd : D ∈ Submodule.span k (Set.range T.op)) :
      ∃ s : k, D x = s • x ∧ (a = 0 → s = 0) := by
    induction hd using Submodule.span_induction with
    | mem u hu => obtain ⟨i,rfl⟩ := hu; exact ⟨_,hx i,fun e => by simp [e]⟩
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨r,er,zr⟩ := hu
      obtain ⟨s,es,zs⟩ := hv
      exact ⟨r+s,by rw [LieDerivation.add_apply,er,es,add_smul],fun e => by rw [zr e,zs e,add_zero]⟩
    | smul c u _ hu =>
      obtain ⟨r,er,zr⟩ := hu
      exact ⟨c*r,by rw [LieDerivation.smul_apply,er,mul_smul],fun e => by rw [zr e,mul_zero]⟩
  obtain ⟨s,es,zs⟩ := eval _ mem
  by_cases z : s = 0
  · rw [es,z,zero_smul]
  rw [ad_apply] at es
  exact False.elim (no ⟨a,fun e => z (zs e),t,ht,x,hx,nx,s,z,es⟩)

variable [FiniteDimensional k L] [IsAlgClosed k]

/-- On X_a each square from X_a kills its own generator. A common eigenline
for these squares is therefore annihilated by their polarizations. -/
theorem singular_of_commuting_squares (rank : HasRank k L 2)
    (comm : ∀ a, a ≠ 0 → ∀ x ∈ T.X a, ∀ y ∈ T.X a,
      ⁅square (ad k L x),square (ad k L y)⁆ = 0) : T.SingularSections := by
  intro a ha t ht
  have : Nontrivial (T.X a) := Submodule.nontrivial_iff_ne_bot.mpr (T.rank_two_support a ha)
  let D (x : T.X a) := square (ad k L x.val)
  have st (x : T.X a) {v} (hv : v ∈ T.X a) : D x v ∈ T.X a := by
    simp only [D,square_apply,ad_apply]
    simpa using T.bracket_mem (b := 0) x.2 (T.same_mem_H x.2 hv)
  let F (x : T.X a) : End k (T.X a) := (D x).toLinearMap.restrict (fun _ h => st x h)
  have com (x y v : T.X a) : F x (F y v) = F y (F x v) := by
    have g := DFunLike.congr_fun (comm a ha x x.2 y y.2) v.val
    rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at g
    exact Subtype.ext (sub_eq_zero.mp g)
  obtain ⟨v,nv,ev⟩ := common_vector F com
  have n : v.val ≠ 0 := fun h => nv (Subtype.ext h)
  have kill (x : L) (hx : x ∈ T.X a) : ⁅x,⁅x,v.val⁆⁆ = 0 := by
    by_cases nx : x = 0
    · simp [nx]
    obtain ⟨s,hs⟩ := ev ⟨x,hx⟩
    have e : square (ad k L x) v = s • v.val := congrArg Subtype.val hs
    have z := single rank (square_central hx) ha v.2 hx n nx e
      (show square (ad k L x) x = (0 : k) • x by simp)
    simpa [z] using e
  refine ⟨v,v.2,n,?_⟩
  induction ht using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hu
    have e := kill (x+y) ((T.X a).add_mem hx hy)
    rw [add_lie,add_lie,lie_add,lie_add,kill x hx,kill y hy,zero_add,add_zero,
      leibniz_lie,add_assoc,double_zero k,add_zero] at e
    exact e
  | zero => exact zero_lie _
  | add x y _ _ hx hy => rw [add_lie,hx,hy,add_zero]
  | smul r x _ hx => rw [smul_lie,hx,smul_zero]

theorem singular_of_abelian (rank : HasRank k L 2)
    (comm : ∀ D ∈ T.C, ∀ B ∈ T.C, ⁅D,B⁆ = 0) : T.SingularSections :=
  singular_of_commuting_squares rank fun _ _ _ hx _ hy =>
    comm _ (square_central hx) _ (square_central hy)

/-- The centralizer need not be toral for this conclusion. -/
theorem uniform_of_abelian (rank : HasRank k L 2)
    (comm : ∀ D ∈ T.C, ∀ B ∈ T.C, ⁅D,B⁆ = 0) : T.Uniform :=
  uniform_of_sections rank fun _ => singular_of_abelian rank comm

/-- The nonzero H branch also gives equality with the minimal envelope. -/
theorem SelfCentralizing.nonzero (h : T.SelfCentralizing) (rank : HasRank k L 2) (hz : T.H ≠ ⊥) :
    (∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d) ∧ (envelope k L).toSubmodule = range (ad k L) := by
  obtain ⟨_,_,bound,inner⟩ := numeric_active rank (singular_of_abelian rank h.abelian) (h.active hz)
  refine ⟨bound,restricted_of_central (S := T) ?_⟩
  have sub : Submodule.span k (Set.range T.op) ≤ range (ad k L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; exact inner i
  exact fun D hD => sub (h D hD)

/-- Note 22, numerical conclusions and restrictedness for a self-centralizing torus. -/
theorem SelfCentralizing.note22 (h : T.SelfCentralizing) (rank : HasRank k L 2) :
    T.Uniform ∧ (∃ d ∈ ({1,2,4,8} : Finset ℕ), T.Full d) ∧
    ∀ d, T.Full d → 1 < d → Even d ∧ 2^(d/2) ∣ 2*d ∧
      (envelope k L).toSubmodule = range (ad k L) := by
  obtain ⟨u,flag,bound⟩ := numeric (T := T) fun hz =>
    characters_of_sections rank (singular_of_abelian rank h.abelian) (h.active hz)
  refine ⟨u,bound,?_⟩
  intro d hd big
  have hz : T.H ≠ ⊥ := by
    intro eq
    exact (ne_of_gt big) ((hd.2 1 one_ne_zero).symm.trans ((T.zero_full eq).2 1 one_ne_zero))
  obtain ⟨even,dvd⟩ := (flag d hd).resolve_left (ne_of_gt big)
  exact ⟨even,dvd,(h.nonzero rank hz).2⟩

end LieCharTwo.Frame
