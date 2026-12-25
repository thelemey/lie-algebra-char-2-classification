import LieCharTwo.BinaryForms

namespace LieCharTwo.Frame.Binary
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {a b c : Index n}

namespace Data
variable {β : Form n} (R : Data T β)

def rad (a : Index n) : Submodule k L := T.X a ⊓ R.B.orthogonal (T.X a)

theorem cross (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {x v} (hx : x ∈ T.X a) (hv : v ∈ R.rad b) : ⁅x,v⁆ ∈ R.rad (a+b) := by
  refine ⟨T.bracket_mem hx hv.1, ?_⟩
  intro w hw
  change R.B w ⁅x,v⁆ = 0
  rw [R.sym, R.inv ha hb hab _ hx _ hv.1 _ hw,R.sym]
  exact hv.2 _ (twice a b ▸ T.bracket_mem hx hw)

/-- A same-root bracket involving a radical vector kills every root modulo its radical. -/
theorem kills [LieAlgebra.IsSimple k L] (ha : a ≠ 0) {x v}
    (hx : x ∈ T.X a) (hv : v ∈ R.rad a) (hb : b ≠ 0) {w} (hw : w ∈ T.X b) :
    ⁅w,⁅x,v⁆⁆ ∈ R.rad b := by
  have zz : ∀ i j : Index n, i ≠ j → i+j ≠ 0 := fun _ _ => sum_ne
  have sum := @twice n
  have other {d : Index n} (hd : d ≠ 0) (had : a ≠ d) (y) (hy : y ∈ T.X d) :
      ⁅y,⁅x,v⁆⁆ ∈ R.rad d := by
    have g := R.cross (zz d a had.symm) ha (by simpa) (T.bracket_mem hy hx) hv
    have t := R.cross ha (zz d a had.symm) (by simpa) hx (R.cross hd ha had.symm hy hv)
    rw [show d+a+a=d by rw [add_comm d,add_comm _ a,sum]] at g
    rw [add_comm d a,sum] at t
    rw [leibniz_lie]; exact Submodule.add_mem _ g t
  by_cases e : a = b
  · subst b
    let U := (R.rad a).comap (ad k L ⁅x,v⁆).toLinearMap
    have le : T.X a ≤ U := by
      apply layers T β R.nd ha (R.ba a)
      intro i j e y hy z hz
      have hi := (adj_ne i.2).2
      have hj := (adj_ne j.2).2
      have ni : a ≠ i.val := fun h => zero_ne_one ((R.ba a).symm.trans ((congrArg (β a) h).trans i.2))
      have nj : a ≠ j.val := fun h => zero_ne_one ((R.ba a).symm.trans ((congrArg (β a) h).trans j.2))
      have ij : i.val ≠ j.val := by intro h; rw [h,add_self] at e; exact ha e.symm
      change ad k L ⁅x,v⁆ ⁅y,z⁆ ∈ R.rad a
      rw [ad_apply,leibniz_lie,swap_lie k ⁅x,v⁆ y,swap_lie k ⁅x,v⁆ z,swap_lie k ⁅y,⁅x,v⁆⁆]
      have g := R.cross hj hi ij.symm hz (other hi ni y hy)
      have t := R.cross hi hj ij hy (other hj nj z hz)
      rw [add_comm,e] at g
      rw [e] at t
      exact Submodule.add_mem _ g t
    rw [swap_lie k w, ← ad_apply (k := k)]
    exact le hw
  · exact other hb e w hw

/-- Nonvanishing at just one weight implies nondegeneracy at every weight. -/
theorem nondegenerate [LieAlgebra.IsSimple k L]
    (nz : ∃ d : Index n, d ≠ 0 ∧ ∃ x ∈ T.X d, ∃ y ∈ T.X d, R.B x y ≠ 0)
    (ha : a ≠ 0) : (R.B.restrict (T.X a)).Nondegenerate := by
  obtain ⟨d,hd,x,hx,y,hy,ne⟩ := nz
  let S : Set L := {w | ∃ b, b ≠ 0 ∧ (w ∈ R.rad b ∨ ∃ u ∈ T.X b, ∃ v ∈ R.rad b, ⁅u,v⁆ = w)}
  let I := Submodule.span k S
  have sub {b} (hb : b ≠ 0) {w} (h : w ∈ R.rad b) : w ∈ I :=
    Submodule.subset_span (show w ∈ S from ⟨b,hb,Or.inl h⟩)
  have stable {b} (hb : b ≠ 0) (p) (hp : p ∈ T.X b) (w) (hw : w ∈ I) : ⁅p,w⁆ ∈ I := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c,hc,g | ⟨u,hu,v,hv,rfl⟩⟩ := hw
      · by_cases eq : b = c
        · subst c; exact Submodule.subset_span (show ⁅p,w⁆ ∈ S from ⟨b,hb,Or.inr ⟨_,hp,_,g,rfl⟩⟩)
        · exact sub ((fun _ _ => sum_ne) b c eq) (R.cross hb hc eq hp g)
      · exact sub hb (R.kills hc hu hv hb hp)
    | zero => simp
    | add p q _ _ hp hq => rw [lie_add]; exact I.add_mem hp hq
    | smul r p _ hp => rw [lie_smul]; exact I.smul_mem r hp
  have ib : I = ⊥ := by
    by_contra hn
    have top := Binary.stable T β R.nd hd I hn (fun _ => @stable _)
    obtain ⟨P,fix,kill⟩ := T.selector d
    have le : I ≤ (LinearMap.ker (R.B x)).comap P := by
      apply Submodule.span_le.mpr
      intro w
      change w ∈ S → R.B x (P w) = 0
      rintro ⟨b,hb,g | ⟨u,hu,v,hv,rfl⟩⟩
      · by_cases eq : b = d
        · subst b; rw [fix _ g.1]; exact g.2 x hx
        · rw [kill b eq w g.1,map_zero]
      · rw [kill 0 hd.symm _ (T.same_mem_H hu hv.1),map_zero]
    exact ne ((congrArg (R.B x) (fix y hy)).symm.trans (le (show y ∈ I by rw [top]; trivial)))
  have left (v : T.X a) (h : ∀ w : T.X a, R.B v w = 0) : v = 0 := by
    have g : v.val ∈ R.rad a := ⟨v.2, fun w hw => (R.sym w v).trans (h ⟨w,hw⟩)⟩
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp ib _ (sub ha g))
  exact ⟨left, fun v h => left v (fun w => (R.sym v w).trans (h w))⟩

end Data
end LieCharTwo.Frame.Binary
