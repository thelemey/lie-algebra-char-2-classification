import LieCharTwo.RootForms

namespace LieCharTwo
open Module

/-- A minimal nonzero invariant subspace supplies a simultaneous eigenvector. -/
theorem common_vector {k V ι : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Nontrivial V] (F : ι → End k V)
    (comm : ∀ i j x, F i (F j x) = F j (F i x)) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, ∃ c : k, F i x = c • x := by
  classical
  let P (U : Submodule k V) := U ≠ ⊥ ∧ ∀ i, ∀ x ∈ U, F i x ∈ U
  have ex : ∃ n, ∃ U : Submodule k V, P U ∧ finrank k U = n :=
    ⟨_,⊤,⟨top_ne_bot, fun _ _ _ => trivial⟩,rfl⟩
  obtain ⟨U,⟨hu,stable⟩,dim⟩ := Nat.find_spec ex
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu
  obtain ⟨x,hx⟩ := exists_ne (0 : U)
  refine ⟨x,fun h => hx (Subtype.ext h),?_⟩
  intro i
  obtain ⟨c,hc⟩ := End.exists_eigenvalue ((F i).restrict (stable i))
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  let W := U ⊓ (F i).eigenspace c
  have pw : P W := by
    constructor
    · intro he
      have hm : (v : V) ∈ W := ⟨v.2, End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)⟩
      exact hv.2 (Subtype.ext ((Submodule.eq_bot_iff _).mp he _ hm))
    · rintro j y ⟨hy,hc'⟩
      refine ⟨stable j _ hy,End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm, End.mem_eigenspace_iff.mp hc', map_smul]
  have le : finrank k U ≤ finrank k W := dim ▸ Nat.find_min' ex ⟨W,pw,rfl⟩
  have eq : U = W := (Submodule.eq_of_le_of_finrank_le inf_le_left le).symm
  exact ⟨c,End.mem_eigenspace_iff.mp (show x.val ∈ W from eq ▸ x.2).2⟩

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  [LieAlgebra.IsSimple k L]
namespace Frame
variable (T : Frame k L 2) {a b : Index 2}

theorem two_generate (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    let W := T.X a ⊔ T.X b
    W ⊔ brackets W = ⊤ := by
  intro W
  apply odd_span_top
  · intro hw; exact T.rank_two_support a ha (bot_unique (hw ▸ (show T.X a ≤ W from le_sup_left)))
  intro x w hw
  have hx : x ∈ ⨆ j, T.X j := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun z => ⁅z,w⁆ ∈ W ⊔ brackets W) hx ?_ (by simp) ?_
  · intro j z hz
    have cases : ∀ i l j : Index 2, i ≠ 0 → l ≠ 0 → i ≠ l →
        j = i ∨ j = l ∨ (j+i=i ∨ j+i=l) ∧ (j+l=i ∨ j+l=l) := by decide
    rcases cases a b j ha hb hab with rfl | rfl | ⟨h,g⟩
    · exact Submodule.mem_sup_right (pair_mem (Submodule.mem_sup_left hz) hw)
    · exact Submodule.mem_sup_right (pair_mem (Submodule.mem_sup_right hz) hw)
    have lift {r} (u : L) (hu : u ∈ T.X r) (hr : j+r=a ∨ j+r=b) : ⁅z,u⁆ ∈ W := by
      have q := T.bracket_mem hz hu
      rcases hr with e | e <;> rw [e] at q
      · exact Submodule.mem_sup_left q
      · exact Submodule.mem_sup_right q
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    rw [lie_add]
    exact Submodule.mem_sup_left (W.add_mem (lift u hu h) (lift v hv g))
  · intro u v hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv

/-- Stability under two distinct nonzero roots suffices for an ideal. -/
theorem stable_two (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (I : Submodule k L)
    (ne : I ≠ ⊥) (sa : ∀ x ∈ T.X a, ∀ y ∈ I, ⁅x,y⁆ ∈ I)
    (sb : ∀ x ∈ T.X b, ∀ y ∈ I, ⁅x,y⁆ ∈ I) : I = ⊤ := by
  let W := T.X a ⊔ T.X b
  have ht : W ⊔ brackets W = ⊤ := T.two_generate ha hb hab
  have sw (w : L) (hw : w ∈ W) (x : L) (hx : x ∈ I) : ⁅w,x⁆ ∈ I := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    rw [add_lie]; exact I.add_mem (sa u hu x hx) (sb v hv x hx)
  have ideal (x y : L) (hy : y ∈ I) : ⁅x,y⁆ ∈ I := by
    have hx : x ∈ W ⊔ brackets W := by rw [ht]; trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_lie]
    apply I.add_mem (sw _ hu _ hy)
    clear hx
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p,hp,q,hq,rfl⟩ := hz
      rw [twice_lie k]; exact I.add_mem (sw _ hp _ (sw _ hq _ hy)) (sw _ hq _ (sw _ hp _ hy))
    | zero => simp
    | add p q _ _ hp hq => rw [add_lie]; exact I.add_mem hp hq
    | smul r p _ hp => rw [smul_lie]; exact I.smul_mem r hp
  let J : LieIdeal k L := ⟨I,fun {x y} hy => ideal x y hy⟩
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J with e | e
  · exact (ne (congrArg (fun J : LieIdeal k L => J.toSubmodule) e)).elim
  · exact congrArg (fun J : LieIdeal k L => J.toSubmodule) e

variable [IsAlgClosed k] [FiniteDimensional k L]

/-- If H vanishes, a common eigenline for the even words in ad(X_a) generates
an ideal whose projection back to X_b is still that line. -/
theorem zero_mult (hz : T.H = ⊥) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : T.mult b = 1 := by
  have e : a + (a+b) = b := (by decide : ∀ i j : Index 2, i+(i+j)=j) _ _
  have f : b + (a+b) = a := (by decide : ∀ i j : Index 2, j+(i+j)=i) _ _
  have ab {j : Index 2} {x y : L} (hx : x ∈ T.X j) (hy : y ∈ T.X j) : ⁅x,y⁆ = 0 :=
    (Submodule.eq_bot_iff _).mp hz _ (T.same_mem_H hx hy)
  have com (x y : T.X a) (v : L) : ⁅x.val,⁅y.val,v⁆⁆ = ⁅y.val,⁅x.val,v⁆⁆ := by
    rw [leibniz_lie, ab x.2 y.2, zero_lie, zero_add]
  let F (p : T.X a × T.X a) : End k (T.X b) := (T.move p.1 e).comp (T.move p.2 rfl)
  have commute (p q : T.X a × T.X a) (v : T.X b) : F p (F q v) = F q (F p v) := by
    apply Subtype.ext
    change ad k L p.1 (ad k L p.2 (ad k L q.1 (ad k L q.2 v))) =
      ad k L q.1 (ad k L q.2 (ad k L p.1 (ad k L p.2 v)))
    simp only [ad_apply]
    rw [com p.2 q.1, com p.1 q.1, com p.2 q.2, com p.1 q.2]
  have : Nontrivial (T.X b) := Submodule.nontrivial_iff_ne_bot.mpr (T.rank_two_support b hb)
  obtain ⟨v,hv,ev⟩ := common_vector F commute
  let u := v.val
  have hu : u ∈ T.X b := v.2
  have hn : u ≠ 0 := fun h => hv (Subtype.ext h)
  let S : Set L := {w | w = u ∨ (∃ x ∈ T.X a, ⁅x,u⁆ = w) ∨
    ∃ z ∈ T.X b, ∃ x ∈ T.X a, ⁅z,⁅x,u⁆⁆ = w}
  let I := Submodule.span k S
  have iu : u ∈ I := Submodule.subset_span (show u ∈ S from Or.inl rfl)
  have iv (x : L) (hx : x ∈ T.X a) : ⁅x,u⁆ ∈ I :=
    Submodule.subset_span (show ⁅x,u⁆ ∈ S from Or.inr (Or.inl ⟨_,hx,rfl⟩))
  have root (z : L) (h : z ∈ T.X b) (x : L) (g : x ∈ T.X a) : ⁅z,⁅x,u⁆⁆ ∈ T.X a :=
    f ▸ T.bracket_mem h (T.bracket_mem g hu)
  have onSpan (p : L) (g : ∀ w ∈ S, ⁅p,w⁆ ∈ I) : ∀ w ∈ I, ⁅p,w⁆ ∈ I := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact g _ hw
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact I.add_mem hx hy
    | smul r x _ hx => rw [lie_smul]; exact I.smul_mem r hx
  have top : I = ⊤ := by
    apply T.stable_two ha hb hab I (fun h => hn ((Submodule.eq_bot_iff _).mp h _ iu))
    · intro p hp
      apply onSpan
      rintro _ (rfl | ⟨x,hx,rfl⟩ | ⟨z,hz',x,hx,rfl⟩)
      · exact iv p hp
      · obtain ⟨r,hr⟩ := ev (⟨p,hp⟩,⟨x,hx⟩)
        have eq : ad k L p (ad k L x u) = r • u := congrArg Subtype.val hr
        rw [ad_apply,ad_apply] at eq
        rw [eq]; exact I.smul_mem _ iu
      · rw [ab hp (root z hz' x hx)]; exact I.zero_mem
    · intro p hp
      apply onSpan
      rintro _ (rfl | ⟨x,hx,rfl⟩ | ⟨z,hz',x,hx,rfl⟩)
      · rw [ab hp hu]; exact I.zero_mem
      · exact Submodule.subset_span (show ⁅p,⁅x,u⁆⁆ ∈ S from Or.inr (Or.inr ⟨_,hp,_,hx,rfl⟩))
      · rw [leibniz_lie z x u, ab hz' hu, lie_zero, add_zero, swap_lie k ⁅z,x⁆ u,
          leibniz_lie p u, ab hp hu, zero_lie, zero_add, swap_lie k u, swap_lie k z x]
        exact iv _ (f ▸ T.bracket_mem hp (T.bracket_mem hx hz'))
  obtain ⟨P,fix,kill⟩ := T.selector b
  have eq : T.X b = k ∙ u := by
    apply le_antisymm _ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr hu)
    have le : I ≤ (k ∙ u).comap P := by
      apply Submodule.span_le.mpr
      intro t
      change t ∈ S → P t ∈ k ∙ u
      rintro (rfl | ⟨x,hx,rfl⟩ | ⟨z,hz',x,hx,rfl⟩)
      · rw [fix u hu]; exact Submodule.mem_span_singleton_self u
      · rw [kill (a+b) (by simpa) _ (T.bracket_mem hx hu)]; simp
      · rw [kill a hab _ (root z hz' x hx)]; simp
    intro w hw
    rw [← fix w hw]
    exact le (show w ∈ I by rw [top]; trivial)
  unfold mult
  rw [eq, finrank_span_singleton hn]

theorem zero_full (hz : T.H = ⊥) : T.Full 1 := by
  refine ⟨by decide,fun b hb => ?_⟩
  by_cases h : b = 1
  · subst b; exact T.zero_mult (a := ![1,0]) hz (by decide) hb (by decide)
  · exact T.zero_mult hz one_ne_zero hb (Ne.symm h)

theorem zero_dim (hz : T.H = ⊥) : finrank k L = 3 := by
  rw [T.dim_full (T.zero_full hz),hz,finrank_bot]
  decide

end Frame
end LieCharTwo
