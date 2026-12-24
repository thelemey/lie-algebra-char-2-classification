import LieCharTwo.Multiplicity

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a : Index 2} {x y : L} {V : Submodule k L}
  {D B : LieDerivation k L L}

theorem sq_smul (c : k) (D : LieDerivation k L L) : square (c • D) = (c*c) • square D := by
  ext v; rw [square_apply,LieDerivation.smul_apply,LieDerivation.smul_apply,map_smul,
    LieDerivation.smul_apply,square_apply,mul_smul]

theorem sq_sum {ι : Type*} (F : ι → LieDerivation k L L) (comm : ∀ i j, ⁅F i,F j⁆ = 0)
    (g : ι → k) (s : Finset ι) :
    square (∑ i ∈ s, g i • F i) = ∑ i ∈ s, (g i*g i) • square (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; ext v; simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,sq_add,sq_smul,ih,lie_sum]
    simp only [smul_lie (R := k),lie_smul (R := k),comm,smul_zero,Finset.sum_const_zero,add_zero]

variable [FiniteDimensional k L] [IsAlgClosed k]

/-- If commuting solutions of R² + R = c D lie in a fixed subspace for every c,
then D belongs to that subspace. This replaces coefficient extraction along a curve. -/
theorem square_family (I : Submodule k (LieDerivation k L L)) (R : k → LieDerivation k L L)
    (mem : ∀ c, R c ∈ I) (comm : ∀ c d, ⁅R c,R d⁆ = 0)
    (eq : ∀ c, square (R c) = R c + c • D) : D ∈ I := by
  classical
  by_contra no
  obtain ⟨b,hb,sp,li⟩ := exists_linearIndependent k (Set.range R)
  have : Finite b := li.finite
  let _ := Fintype.ofFinite b
  let F : b → LieDerivation k L L := Subtype.val
  choose t ht using fun i : b => (show ∃ r, R r = F i from hb i.2)
  have e (i) : square (F i) = F i + t i • D := by rw [← ht,eq]
  have co (i j) : ⁅F i,F j⁆ = 0 := by rw [← ht i,← ht j,comm]
  let vals (f : b → ZMod 2) := ∑ i, scalar k (f i) * t i
  apply Set.infinite_univ (Set.finite_range vals |>.subset ?_)
  intro c _
  have h : R c ∈ Submodule.span k (Set.range F) := by
    rw [show Set.range F = b from Subtype.range_coe,sp]
    exact Submodule.subset_span ⟨c,rfl⟩
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp h
  have a := sq_sum F co g Finset.univ
  rw [hg,eq] at a
  simp only [e,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul] at a
  let r := ∑ i, (g i*g i) * t i
  have diff : (c-r) • D = (∑ i, (g i*g i) • F i) - R c := by
    rw [sub_smul]; unfold r; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,a])
  have cr : c = r := by
    by_contra ne
    apply no
    have m : (c-r) • D ∈ I := by
      rw [diff]; exact I.sub_mem (I.sum_mem fun i _ => I.smul_mem _ (by rw [← ht]; exact mem _)) (mem _)
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr ne)] using I.smul_mem (c-r)⁻¹ m
  rw [sub_eq_zero.mpr cr,zero_smul,eq_comm,sub_eq_zero,← hg] at diff
  have fixed := Fintype.linearIndependent_iffₛ.mp li (fun i => g i*g i) g diff
  have bit (i) : ∃ v, scalar k v = g i := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (fixed i) with h | h
    · exact ⟨0,by rw [map_zero,h]⟩
    · exact ⟨1,by rw [map_one,h]⟩
  choose f hf using bit
  exact ⟨f,by simp only [vals,hf,cr,r,fixed]⟩

/-- Choose a correction in the double centralizer of the root vector. -/
theorem commuting_switch (ha : a ≠ 0) (hx : x ∈ T.X a) :
    ∃ R, T.Switch a (T.X a) x 0 R ∧ ∀ B : LieDerivation k L L, B x = 0 → ⁅R,B⁆ = 0 := by
  obtain ⟨i,hi⟩ := pick_bit ha
  let H := T.op i
  let X := ad k L x
  have idem : square H = H := by ext v; exact T.idem i v
  have he : ⁅H,X⁆ = X := by
    have g : H x = scalar k (a i) • x := hx i
    rw [show X = ad k L x from rfl,bracket_ad,g,hi,map_one,one_smul]
  let P (A : LieDerivation k L L) := ∃ R ∈ T.steady (T.X a), A = H+(X+R) ∧ R x = 0 ∧
    ∀ B : LieDerivation k L L, B x = 0 → ⁅R,B⁆ = 0
  have start : P (H+X) := ⟨0,Submodule.zero_mem _,by simp⟩
  have calcSq (R : LieDerivation k L L) (hr : R ∈ T.steady (T.X a)) :
      square (H+(X+R)) = H + (X + square (X+R)) := by
    rw [sq_add,idem,lie_add,he,show ⁅H,R⁆ = 0 from hr.1.2 i,add_zero,add_assoc,add_comm (square _)]
  have step (A) (g : P A) (c : k) : P (A + c • (square A - A)) := by
    obtain ⟨R,hr,rfl,rx,comm⟩ := g
    have xr : ⁅X,R⁆ = 0 := by rw [swap_lie k,show X = ad k L x from rfl,bracket_ad,rx,map_zero]
    rw [calcSq R hr,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,sq_add X R,xr,add_zero]
    let F := square X + square R - R
    let I := T.steady (T.X a)
    have ex : square X ∈ I := ⟨square_central hx,fun _ hv => preserve (square_central hx) hv⟩
    have fe : F ∈ I := I.sub_mem (I.add_mem ex (steady_sq hr)) hr
    have fx : F x = 0 := by simp [F,LieDerivation.sub_apply,LieDerivation.add_apply,X,rx]
    refine ⟨R+c • F,I.add_mem hr (I.smul_mem _ fe),by rw [add_assoc,add_assoc],?_,?_⟩
    · rw [LieDerivation.add_apply,LieDerivation.smul_apply,rx,fx,smul_zero,add_zero]
    intro B hb
    have xb : ⁅X,B⁆ = 0 := by rw [swap_lie k,show X = ad k L x from rfl,bracket_ad,hb,map_zero]
    unfold F
    rw [add_lie,comm B hb,smul_lie (R := k),sub_lie,add_lie,square_bracket,square_bracket,
      xb,comm B hb,lie_zero,lie_zero,add_zero,sub_zero,smul_zero,add_zero]
  obtain ⟨A,⟨R,hr,rfl,rx,comm⟩,id⟩ := toralize P start step
  have e : square (H+(X+R)) = H+(X+R) := by ext v; exact id v
  rw [calcSq R hr] at e
  exact ⟨R,⟨hx,hr,rx,by simpa using (T.X a).neg_mem hx,add_left_cancel (add_left_cancel e)⟩,comm⟩

variable [LieAlgebra.IsSimple k L]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem active_of_sum (h : T.op 0 + T.op 1 ∈ range (ad k L)) : T.Active := by
  obtain ⟨t,ht⟩ := h
  have t0 : t ∈ T.H := by
    intro j
    simp only [Pi.zero_apply,map_zero,zero_smul]
    apply simple_ad_injective (k := k)
    rw [← bracket_ad,ht,map_zero,lie_add,tor_comm,tor_comm,add_zero]
  let a : Index 2 := ![1,0]
  have ha : a ≠ 0 := by decide
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp (T.rank_two_support a ha)
  refine ⟨a,ha,t,t0,v,hv,nv,1,one_ne_zero,?_⟩
  rw [← ad_apply (k := k),ht,LieDerivation.add_apply]
  have h0 : T.op 0 v = scalar k 1 • v := hv 0
  have h1 : T.op 1 v = scalar k 0 • v := hv 1
  rw [h0,h1,map_one,map_zero,zero_smul,add_zero]

/-- The two tori share a nonzero inner toral element, even when both generators change. -/
theorem active_switch (rank : HasRank k L 2) (act : T.Active) {S : Frame k L 2}
    (hs : ∀ i, S.op i = T.op i + scalar k (a i) • D) : S.Active := by
  have h := (note22_active rank act).2.2.2
  by_cases z : ∃ i, a i = 0
  · obtain ⟨i,hi⟩ := z
    apply active_of_inner (i := i); rw [hs,hi,map_zero,zero_smul,add_zero]; exact h i
  push Not at z
  have g (i) : a i = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (z i)
  apply active_of_sum
  rw [hs,hs,g,g,map_one,one_smul,add_add_add_comm,double_zero k,add_zero]
  exact Submodule.add_mem _ (h 0) (h 1)

/-- Every solution used to switch an active torus is inner. -/
theorem Switch.inner (p : T.Switch a V x y D) (rank : HasRank k L 2) (act : T.Active)
    (ha : a ≠ 0) (nx : x ≠ 0) : D ∈ range (ad k L) := by
  obtain ⟨S,hs⟩ := p.frame ha nx
  have h := active_switch rank act hs
  obtain ⟨i,hi⟩ := pick_bit ha
  have u := (note22_active rank h).2.2.2 i
  rw [hs,hi,map_one,one_smul] at u
  exact ((range (ad k L)).add_mem_iff_right ⟨x,rfl⟩).mp
    (((range (ad k L)).add_mem_iff_right ((note22_active rank act).2.2.2 i)).mp u)

/-- All homogeneous squares of nonzero weight are inner. -/
theorem inner_square (rank : HasRank k L 2) (act : T.Active) (ha : a ≠ 0) (hx : x ∈ T.X a) :
    square (ad k L x) ∈ range (ad k L) := by
  by_cases nx : x = 0
  · rw [nx]; exact ⟨0,by ext v; simp⟩
  have ex (c : k) : ∃ R ∈ range (ad k L), R x = 0 ∧
      (∀ B : LieDerivation k L L, B x = 0 → ⁅R,B⁆ = 0) ∧
      square R = R + c • square (ad k L x) := by
    by_cases z : c = 0
    · exact ⟨0,Submodule.zero_mem _,by simp [z]; ext v; simp⟩
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by decide)
    rw [pow_two] at hu
    have nu : u ≠ 0 := fun h => z (by rw [← hu,h,zero_mul])
    obtain ⟨R,p,g⟩ := commuting_switch ha ((T.X a).smul_mem u hx)
    have rx := p.zero
    rw [map_smul] at rx
    refine ⟨R,p.inner rank act ha (smul_ne_zero nu nx),(smul_eq_zero.mp rx).resolve_left nu,
      fun B hb => g _ (by rw [map_smul,hb,smul_zero]),?_⟩
    have e := p.eqn
    rw [sq_add,swap_lie k (ad k L _) R,bracket_ad,p.zero,map_zero,add_zero,map_smul,sq_smul,hu] at e
    nth_rw 2 [← e]
    rw [add_comm _ (square R),add_assoc,double_zero k,add_zero]
  choose R mem kill comm sq using ex
  exact square_family _ R mem (fun c d => comm c _ (kill d)) sq

/-- Vectors whose adjoint square is inner form a subspace. -/
def closedSquares (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] : Submodule k L where
  carrier := {x | square (ad k L x) ∈ range (ad k L)}
  zero_mem' := ⟨0,by ext v; simp⟩
  add_mem' := by
    intro x y hx hy
    change square (ad k L (x+y)) ∈ range (ad k L)
    rw [sq_ad]; exact Submodule.add_mem _ (Submodule.add_mem _ hx hy) ⟨_,rfl⟩
  smul_mem' := by
    intro r x hx
    change square (ad k L (r • x)) ∈ range (ad k L)
    rw [map_smul,sq_smul]; exact Submodule.smul_mem _ _ hx

/-- The switched projection of y has the same nonzero weight for the new frame.
Subtracting its two old root components leaves the bracket in the zero space. -/
theorem inner_bracket_square (rank : HasRank k L 2) (act : T.Active) (ha : a ≠ 0)
    (hx : x ∈ T.X a) (hy : y ∈ T.X a) : ⁅x,y⁆ ∈ closedSquares k L := by
  by_cases nx : x = 0
  · rw [nx,zero_lie]; exact Submodule.zero_mem _
  obtain ⟨R,p,_⟩ := commuting_switch ha hx
  obtain ⟨S,hs⟩ := p.frame ha nx
  let w := y + (⁅x,y⁆ + R y)
  have eval (i) : S.op i y = scalar k (a i) • w := by
    have g : T.op i y = scalar k (a i) • y := hy i
    rw [hs,LieDerivation.add_apply,LieDerivation.smul_apply,LieDerivation.add_apply,ad_apply,g,← smul_add]
  obtain ⟨j,hj⟩ := pick_bit ha
  have fix : S.op j y = w := by rw [eval,hj,map_one,one_smul]
  have hw : w ∈ S.X a := by
    intro i
    calc
      S.op i w = S.op j (S.op i y) := by rw [← fix,S.commute]
      _ = scalar k (a i) • w := by rw [eval,map_smul,← fix,S.idem]
  have u : w ∈ closedSquares k L := inner_square rank (active_switch rank act hs) ha hw
  have v : y ∈ closedSquares k L := inner_square rank act ha hy
  have t : R y ∈ closedSquares k L := inner_square rank act ha (p.even.2 _ hy)
  exact ((closedSquares k L).add_mem_iff_left t).mp (((closedSquares k L).add_mem_iff_right v).mp u)

/-- Note 22 §3. Activity of one maximal torus gives restrictedness of L. -/
theorem restricted_of_active (rank : HasRank k L 2) (act : T.Active) :
    (envelope k L).toSubmodule = range (ad k L) := by
  have j (a) (ha : a ≠ 0) : T.J a ≤ closedSquares k L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact inner_bracket_square rank act ha hx hy
  have h : T.H ≤ closedSquares k L := by
    let b : Index 2 := ![0,1]
    have hb : b ≠ 0 := by decide
    exact (split_H one_ne_zero hb (by decide)).trans (sup_le (j 1 one_ne_zero) (j b hb))
  have all : (⊤ : Submodule k L) ≤ closedSquares k L := by
    rw [← T.span_weights]
    apply iSup_le
    intro a
    by_cases ha : a = 0
    · subst a; exact h
    · exact fun _ hx => inner_square rank act ha hx
  let I := range (ad k L)
  apply le_antisymm
  · intro D hD
    change Generated D at hD
    induction hD with
    | base x => exact ⟨_,rfl⟩
    | add _ _ u v => exact I.add_mem u v
    | smul r _ u => exact I.smul_mem r u
    | bracket _ _ _ v => exact bracket_inner _ v
    | sq _ u => obtain ⟨x,rfl⟩ := u; exact all (x := x) trivial
  · rintro D ⟨x,rfl⟩; exact ad_mem x

theorem active_iff_restricted (T : Frame k L 2) (rank : HasRank k L 2) :
    T.Active ↔ (envelope k L).toSubmodule = range (ad k L) := by
  refine ⟨restricted_of_active rank,fun h => active_of_inner (i := 0) ?_⟩
  rw [← h]; exact T.inside 0

/-- The non-nilpotent branch transfers to every maximal torus. -/
theorem active_iff_active (T S : Frame k L 2) (rank : HasRank k L 2) :
    T.Active ↔ S.Active := by rw [T.active_iff_restricted rank,S.active_iff_restricted rank]

/-- A single active frame gives all the conclusions of §3 for every frame. -/
theorem note22_of_active (T : Frame k L 2) (rank : HasRank k L 2)
    (act : ∃ S : Frame k L 2, S.Active) :
    (envelope k L).toSubmodule = range (ad k L) ∧ T.Uniform ∧
    (∀ d, T.Full d → Even d ∧ 2^(d/2) ∣ 2*d) ∧ ∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d := by
  obtain ⟨S,h⟩ := act
  have e := restricted_of_active rank h
  exact ⟨e,T.rank_two_uniform rank,T.note22_restricted rank e⟩

/-- The nonzero weights are all present and have a common positive dimension. -/
theorem rank_two_full (T : Frame k L 2) (rank : HasRank k L 2) : ∃ d, T.Full d := by
  have ne : T.mult 1 ≠ 0 := fun h => T.rank_two_support 1 one_ne_zero (Submodule.finrank_eq_zero.mp h)
  exact ⟨_,Nat.pos_of_ne_zero ne,fun a ha => T.rank_two_uniform rank a 1 ha one_ne_zero
    (T.rank_two_support a ha) (T.rank_two_support _ one_ne_zero)⟩

theorem zero_iff_three (T : Frame k L 2) (rank : HasRank k L 2) : T.H = ⊥ ↔ finrank k L = 3 := by
  refine ⟨T.zero_dim,fun h => ?_⟩
  obtain ⟨d,hd⟩ := T.rank_two_full rank
  have g := T.dim_full hd
  have pos := hd.1
  apply Submodule.finrank_eq_zero.mp
  norm_num at g
  omega

/-- Corollary 15.3 is now the only input to the numerical and restrictedness claims. -/
theorem active_of_nil_case (T : Frame k L 2) (rank : HasRank k L 2)
    (nilCase : (∀ S : Frame k L 2, ¬S.Active) → finrank k L = 3) (hz : T.H ≠ ⊥) : T.Active := by
  by_contra no
  apply hz
  exact (T.zero_iff_three rank).mpr (nilCase fun S h => no ((S.active_iff_active T rank).mp h))

theorem note22_of_nil_case (T : Frame k L 2) (rank : HasRank k L 2)
    (nilCase : (∀ S : Frame k L 2, ¬S.Active) → finrank k L = 3) :
    T.Uniform ∧ (∃ d ∈ ({1,2,4,8} : Finset ℕ), T.Full d) ∧
    ∀ d, T.Full d → 1 < d → Even d ∧ 2^(d/2) ∣ 2*d ∧
      (envelope k L).toSubmodule = range (ad k L) := by
  obtain ⟨u,flag,bound⟩ := numeric (T := T) fun hz =>
    characters_of_sections rank (T.singular_sections rank) (T.active_of_nil_case rank nilCase hz)
  refine ⟨u,bound,?_⟩
  intro d hd big
  have hz : T.H ≠ ⊥ := by
    intro eq
    exact (ne_of_gt big) ((hd.2 1 one_ne_zero).symm.trans ((T.zero_full eq).2 1 one_ne_zero))
  obtain ⟨even,dvd⟩ := (flag d hd).resolve_left (ne_of_gt big)
  exact ⟨even,dvd,restricted_of_active rank (T.active_of_nil_case rank nilCase hz)⟩

end LieCharTwo.Frame
