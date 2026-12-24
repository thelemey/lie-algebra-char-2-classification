import LieCharTwo.Restricted

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a : Index 2} {x y : L} {V : Submodule k L}
  {D B : LieDerivation k L L}

variable {b c : Index 2}

/-- The nonzero toral element vanishing on a. -/
structure Wall (T : Frame k L 2) (a : Index 2) where
  ne : a ≠ 0
  K : LieDerivation k L L
  inside : K ∈ envelope k L
  ev : ∀ b, ∀ x ∈ T.X b, K x = if b = 0 ∨ b = a then 0 else x

set_option synthInstance.maxSize 512 in
theorem wall (T : Frame k L 2) (ha : a ≠ 0) : Nonempty (T.Wall a) := by
  by_cases z : ∃ i, a i = 0
  · obtain ⟨i,hi⟩ := z
    refine ⟨⟨ha,T.op i,T.inside i,?_⟩⟩
    intro b x hx
    have g : T.op i x = scalar k (b i) • x := hx i
    rw [g]; split_ifs with h
    · rcases h with rfl | rfl <;> simp_all
    · have bit : ∀ a b : Index 2, ∀ i, a ≠ 0 → a i = 0 → ¬(b = 0 ∨ b = a) → b i = 1 := by decide
      rw [bit a b i ha hi h,map_one,one_smul]
  push Not at z
  have one : a = 1 := funext fun i => (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ (z i)
  subst a
  refine ⟨⟨one_ne_zero,T.op 0 + T.op 1,(envelope k L).add_mem (T.inside _) (T.inside _),?_⟩⟩
  intro b x hx
  have bit : ∀ t : Index 2, t 0 + t 1 = if t = 0 ∨ t = 1 then 0 else 1 := by decide
  have h (i) : T.op i x = scalar k (b i) • x := hx i
  rw [LieDerivation.add_apply,h,h,← add_smul,← map_add,bit]; split <;> simp

namespace Wall
variable (P : T.Wall a)

def N := ker P.K.toLinearMap

def W := ker (P.K.toLinearMap - LinearMap.id)

theorem even (hx : x ∈ T.X b) (hb : b = 0 ∨ b = a) : x ∈ P.N := by
  change P.K x = 0; rw [P.ev _ _ hx,ite_eq_left hb]

theorem odd (hb : b ≠ 0) (hba : b ≠ a) : T.X b ≤ P.W := by
  intro x hx
  change P.K x - x = 0
  rw [P.ev _ _ hx,ite_eq_right (not_or.mpr ⟨hb,hba⟩),sub_self]

theorem fix (hx : x ∈ P.W) : P.K x = x := sub_eq_zero.mp hx

theorem idem : square P.K = P.K := by
  apply sub_eq_zero.mp
  apply T.detect
  intro b v hv
  rw [LieDerivation.sub_apply,square_apply,P.ev b v hv]
  split <;> simp_all [P.ev b v hv]

theorem lieN (hx : x ∈ P.N) (hy : y ∈ P.N) : ⁅x,y⁆ ∈ P.N := by
  change P.K ⁅x,y⁆ = 0
  rw [LieDerivation.apply_lie_eq_add,show P.K x = 0 from hx,show P.K y = 0 from hy,lie_zero,zero_lie,add_zero]

theorem lieW (hx : x ∈ P.N) (hy : y ∈ P.W) : ⁅x,y⁆ ∈ P.W := by
  change P.K ⁅x,y⁆ - ⁅x,y⁆ = 0
  rw [LieDerivation.apply_lie_eq_add,show P.K x = 0 from hx,P.fix hy,zero_lie,add_zero,sub_self]

theorem decompN (hx : x ∈ P.N) : ∃ t ∈ T.H, ∃ u ∈ T.X a, t+u=x := by
  apply Submodule.mem_sup.mp
  have g : x ∈ ⨆ b, T.X b := by rw [T.span_weights]; trivial
  have eq : x - P.K x = x := by rw [show P.K x = 0 from hx,sub_zero]
  rw [← eq]
  refine Submodule.iSup_induction T.X (motive := fun v => v - P.K v ∈ T.H ⊔ T.X a) g ?_ (by simp) ?_
  · intro b v hv
    rw [P.ev b v hv]; split_ifs with h
    · rw [sub_zero]; rcases h with rfl | rfl
      · exact Submodule.mem_sup_left hv
      · exact Submodule.mem_sup_right hv
    · simp
  · intro u v hu hv; rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ hu hv

set_option synthInstance.maxSize 512 in
theorem cover (hb : b ≠ 0) (hba : b ≠ a) (hc : c ≠ 0) (hca : c ≠ a) (hbc : b ≠ c) :
    P.W ≤ T.X b ⊔ T.X c := by
  intro x hx
  have g : x ∈ ⨆ j, T.X j := by rw [T.span_weights]; trivial
  rw [← P.fix hx]
  refine Submodule.iSup_induction T.X (motive := fun v => P.K v ∈ T.X b ⊔ T.X c) g ?_ (by simp) ?_
  · intro j v hv
    rw [P.ev j v hv]; split_ifs with h
    · simp
    have cases : ∀ a b c j : Index 2, a ≠ 0 → b ≠ 0 → b ≠ a → c ≠ 0 → c ≠ a → b ≠ c →
        ¬(j = 0 ∨ j = a) → j = b ∨ j = c := by decide
    rcases cases a b c j P.ne hb hba hc hca hbc h with rfl | rfl
    · exact Submodule.mem_sup_left hv
    · exact Submodule.mem_sup_right hv
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv

variable [FiniteDimensional k L] [IsAlgClosed k]

/-- Two distinct eigenvalues on W would produce a second toral element fixing
y and killing x, and an active maximal torus containing K. -/
theorem single_W (nilH : ∀ S : Frame k L 2, ¬S.Active) {t : L} (ht : t ∈ P.N)
    (hx : x ∈ P.W) (hy : y ∈ P.W) (nx : x ≠ 0) (ny : y ≠ 0) {c d : k}
    (ex : ⁅t,x⁆ = c • x) (ey : ⁅t,y⁆ = d • y) : c = d := by
  by_contra ne
  have kt : P.K t = 0 := ht
  let A := (d-c)⁻¹ • (ad k L t - c • P.K)
  let Q (B : LieDerivation k L L) := B ∈ envelope k L ∧ ⁅P.K,B⁆ = 0 ∧ B t = 0 ∧ B x = 0 ∧ B y = y
  have init : Q A := by
    refine ⟨(envelope k L).smul_mem _ ((envelope k L).sub_mem (ad_mem _)
      ((envelope k L).smul_mem _ P.inside)),?_,?_,?_,?_⟩
    · unfold A; rw [lie_smul (R := k),lie_sub,bracket_ad,kt,map_zero,lie_smul (R := k),lie_self,
        smul_zero,sub_zero,smul_zero]
    · simp [A,LieDerivation.smul_apply,LieDerivation.sub_apply,kt]
    · simp [A,LieDerivation.smul_apply,LieDerivation.sub_apply,P.fix hx,ex]
    · simp only [A,LieDerivation.smul_apply,LieDerivation.sub_apply,P.fix hy,ad_apply,ey,
        ← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ne))]
  have step (B) (g : Q B) (s : k) : Q (B + s • (square B - B)) := by
    obtain ⟨inB,hB,bt,bx,by'⟩ := g
    refine ⟨(envelope k L).add_mem inB ((envelope k L).smul_mem _
      ((envelope k L).sub_mem (square_mem inB) inB)),?_,?_,?_,?_⟩
    · rw [lie_add,hB,lie_smul (R := k),lie_sub,hB,swap_lie k P.K,square_bracket,
        swap_lie k B P.K,hB,lie_zero,sub_zero,smul_zero,zero_add]
    all_goals simp [LieDerivation.add_apply,LieDerivation.smul_apply,LieDerivation.sub_apply,bt,bx,by']
  obtain ⟨B,⟨inB,hB,bt,bx,by'⟩,id⟩ := toralize Q init step
  let S : Frame k L 2 := {
    op := ![P.K,B]
    inside := by intro i; fin_cases i; exact P.inside; exact inB
    independent := by
      apply Fintype.linearIndependent_iff.mpr
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      have e := DFunLike.congr_fun hg x
      change (g 0 • P.K + g 1 • B) x = 0 at e
      rw [LieDerivation.add_apply,LieDerivation.smul_apply,LieDerivation.smul_apply,
        P.fix hx,bx,smul_zero,add_zero] at e
      have z := (smul_eq_zero.mp e).resolve_right nx
      have f := DFunLike.congr_fun hg y
      change (g 0 • P.K + g 1 • B) y = 0 at f
      rw [z,zero_smul,zero_add,LieDerivation.smul_apply,by'] at f
      fin_cases i; exact z; exact (smul_eq_zero.mp f).resolve_right ny
    commute := by
      intro i j v
      have g := DFunLike.congr_fun hB v
      rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at g
      fin_cases i <;> fin_cases j
      · rfl
      · exact sub_eq_zero.mp g
      · exact (sub_eq_zero.mp g).symm
      · rfl
    idem := by intro i v; fin_cases i; exact DFunLike.congr_fun P.idem v; exact id v }
  have t0 : t ∈ S.H := by intro i; simp only [Pi.zero_apply,map_zero,zero_smul]; fin_cases i; exact kt; exact bt
  apply nilH S
  by_cases z : c = 0
  · refine ⟨1,one_ne_zero,t,t0,y,?_,ny,d,fun h => ne (z.trans h.symm),ey⟩
    intro i; simp only [Pi.one_apply,map_one,one_smul]; fin_cases i; exact P.fix hy; exact by'
  · refine ⟨![1,0],by decide,t,t0,x,?_,nx,c,z,ex⟩
    intro i; fin_cases i
    · change P.K x = scalar k 1 • x; rw [P.fix hx,map_one,one_smul]
    · change B x = scalar k 0 • x; rw [bx,map_zero,zero_smul]

/-- For a fixed zero-weight element it suffices to check the nonzero weights.
At weight zero use maximality, since any centralizing idempotent kills H. -/
theorem nil_of_root_spectrum (rank : HasRank k L 2) {S : Frame k L 2}
    {t : L} (ht : t ∈ S.H)
    (h : ∀ b, b ≠ 0 → ∀ v ∈ S.X b, v ≠ 0 → ∀ c : k, ⁅t,v⁆ = c • v → c = 0) :
    IsNilpotent (ad k L t).toLinearMap := by
  let D := ad k L t
  have cen : D ∈ S.C := ad_central ht
  apply nil_of_spectrum
  intro x nx c ex
  by_contra nc
  let F : End k L := D.toLinearMap - c • LinearMap.id
  have kerF (b) (v) (hv : v ∈ S.X b) (g : F v = 0) : v = 0 := by
    have e : D v = c • v := sub_eq_zero.mp g
    by_contra nv
    by_cases hb : b = 0
    · subst b
      have m : c⁻¹ • D ∈ S.C := ⟨(envelope k L).smul_mem _ cen.1,fun i => by
        rw [lie_smul (R := k),cen.2 i,smul_zero]⟩
      obtain ⟨B,hB,_,fix,id⟩ := separate m (x := 0) (y := v) (map_zero _)
        (by rw [LieDerivation.smul_apply,e,inv_smul_smul₀ nc])
      have vanish : ∀ A ∈ Submodule.span k (Set.range S.op), A v = 0 := by
        intro A hA
        induction hA using Submodule.span_induction with
        | mem u hu => obtain ⟨i,rfl⟩ := hu; simpa using hv i
        | zero => simp
        | add u w _ _ hu hw => rw [LieDerivation.add_apply,hu,hw,add_zero]
        | smul s u _ hu => rw [LieDerivation.smul_apply,hu,smul_zero]
      exact nv (fix.symm.trans (vanish B (maximal_span rank hB id)))
    exact nc (h b hb v hv nv c (by rw [← ad_apply (k := k)]; exact e))
  have onto : range F = ⊤ := by
    rw [← S.span_weights]; apply le_antisymm (by rw [S.span_weights]; exact le_top)
    apply iSup_le
    intro b
    let A : End k (S.X b) := F.restrict fun v hv =>
      (S.X b).sub_mem (preserve cen hv) ((S.X b).smul_mem c hv)
    have sur : Function.Surjective A := LinearMap.injective_iff_surjective.mp
      ((injective_iff_map_eq_zero _).mpr (fun v g => Subtype.ext (kerF b _ v.2 (congrArg Subtype.val g))))
    intro v hv
    obtain ⟨u,hu⟩ := sur ⟨v,hv⟩
    exact ⟨u,congrArg Subtype.val hu⟩
  have inj := LinearMap.injective_iff_surjective.mpr (range_eq_top.mp onto)
  exact nx (inj (by rw [map_zero]; exact sub_eq_zero.mpr ex))

/-- For an inactive frame every zero-weight element acts nilpotently on all of L.
At weight zero use maximality, since any centralizing idempotent kills H. -/
theorem nil_zero (rank : HasRank k L 2) {S : Frame k L 2} (no : ¬S.Active)
    {t : L} (ht : t ∈ S.H) : IsNilpotent (ad k L t).toLinearMap := by
  apply nil_of_root_spectrum rank ht
  intro b hb v hv nv c e
  by_contra nc
  exact no ⟨b,hb,t,ht,v,hv,nv,c,nc,e⟩

/-- A simple quotient of W for the action of N. -/
structure TopFactor (V : Submodule k L) : Prop where
  proper : V < P.W
  stable : ∀ t ∈ P.N, ∀ v ∈ V, ⁅t,v⁆ ∈ V
  maximal : ∀ U : Submodule k L, U ≤ P.W → (∀ t ∈ P.N, ∀ v ∈ U, ⁅t,v⁆ ∈ U) → V < U → U = P.W

omit [IsAlgClosed k] in
theorem factor (ne : P.W ≠ ⊥) : ∃ V, P.TopFactor V := by
  classical
  let Q (n : ℕ) := ∃ V : Submodule k L, V < P.W ∧
    (∀ t ∈ P.N, ∀ v ∈ V, ⁅t,v⁆ ∈ V) ∧ finrank k L - finrank k V = n
  have ex : ∃ n, Q n := ⟨_,⊥,bot_lt_iff_ne_bot.mpr ne,by simp,rfl⟩
  obtain ⟨V,lt,st,dim⟩ := Nat.find_spec ex
  refine ⟨V,lt,st,?_⟩
  intro U sub g h
  by_contra neq
  have le : Nat.find ex ≤ finrank k L - finrank k U :=
    Nat.find_min' ex ⟨U,lt_of_le_of_ne sub neq,g,rfl⟩
  have t := Submodule.finrank_lt_finrank_of_lt h
  have u := Submodule.finrank_le U
  omega

variable {P}

omit [FiniteDimensional k L] [IsAlgClosed k] in
/-- A sum of two nilpotents acting by a scalar modulo V must act by zero there. -/
theorem TopFactor.nil_sum (m : P.TopFactor V) {p q : L} (hp : p ∈ P.N) (hq : q ∈ P.N)
    (np : IsNilpotent (ad k L p).toLinearMap) (nq : IsNilpotent (ad k L q).toLinearMap)
    {c : k} (sc : ∀ z ∈ P.W, ⁅p+q,z⁆ - c • z ∈ V) : ∀ z ∈ P.W, ⁅p+q,z⁆ ∈ V := by
  by_cases zero : c = 0
  · intro z hz; simpa [zero] using sc z hz
  exfalso
  apply m.proper.not_ge
  let A := (ad k L p).toLinearMap
  let B := (ad k L q).toLinearMap
  have e (z) (hz : z ∈ P.W) : A z + B z - c • z ∈ V := by
    change ad k L p z + ad k L q z - _ ∈ V
    rw [ad_apply,ad_apply,← add_lie]; exact sc z hz
  have down (z) (hz : z ∈ P.W) (u : A z ∈ V) (v : B z ∈ V) : z ∈ V := by
    have g := V.sub_mem (V.add_mem u v) (e z hz)
    rw [sub_sub_cancel] at g
    simpa [inv_smul_smul₀ zero] using V.smul_mem c⁻¹ g
  have pull (z) (hz : z ∈ P.W) (u : A z ∈ V) : z ∈ V := by
    obtain ⟨n,hn⟩ := nq
    suffices ∀ i w, w ∈ P.W → A w ∈ V → (B^i) w ∈ V → w ∈ V from
      this n z hz u (by rw [show B^n = 0 from hn]; simp)
    intro i
    induction i with
    | zero => intro w _ _ g; rw [pow_zero] at g; exact g
    | succ i ih =>
      intro w hw aw g
      apply down w hw aw
      rw [pow_succ,mul_apply_eq_comp] at g
      apply ih (B w) (by change ad k L q w ∈ _; rw [ad_apply]; exact P.lieW hq hw) _ g
      have bw : B w - c • w ∈ V := by
        have h := V.sub_mem (e w hw) aw
        rwa [sub_right_comm,add_sub_cancel_left] at h
      have t : A (B w - c • w) ∈ V := by
        change ad k L p _ ∈ V; rw [ad_apply]; exact m.stable _ hp _ bw
      rw [map_sub,map_smul] at t
      simpa using V.add_mem t (V.smul_mem c aw)
  obtain ⟨n,hn⟩ := np
  intro z hz
  suffices ∀ i w, w ∈ P.W → (A^i) w ∈ V → w ∈ V from
    this n z hz (by rw [show A^n = 0 from hn]; simp)
  intro i
  induction i with
  | zero => intro w _ g; rw [pow_zero] at g; exact g
  | succ i ih =>
    intro w hw g
    rw [pow_succ,mul_apply_eq_comp] at g
    exact pull w hw (ih (A w) (by change ad k L p w ∈ _; rw [ad_apply]; exact P.lieW hp hw) g)

variable [LieAlgebra.IsSimple k L]

/-- Switching turns h + [x,h] into a zero-weight element up to an old zero-weight
term. Thus any scalar action of h₀ + [x,h] on the quotient must be zero. -/
theorem TopFactor.mixed (m : P.TopFactor V) (rank : HasRank k L 2)
    (nilH : ∀ S : Frame k L 2, ¬S.Active) {h t : L} (ht : t ∈ T.H) (hx : x ∈ T.X a)
    (hh : h ∈ T.H) {c : k} (sc : ∀ z ∈ P.W, ⁅t+⁅x,h⁆,z⁆ - c • z ∈ V) :
    ∀ z ∈ P.W, ⁅t+⁅x,h⁆,z⁆ ∈ V := by
  have decomp : ∃ S : Frame k L 2, ∃ u ∈ T.H, u+⁅x,h⁆ ∈ S.H := by
    by_cases nx : x = 0
    · exact ⟨T,0,Submodule.zero_mem _,by simp [nx]⟩
    obtain ⟨R,p,_⟩ := commuting_switch P.ne hx
    obtain ⟨S,hs⟩ := p.frame P.ne nx
    obtain ⟨j,hj⟩ := pick_bit P.ne
    have g (i) : S.op i h = scalar k (a i) • (⁅x,h⁆ + R h) := by
      have e : T.op i h = 0 := by simpa using hh i
      rw [hs,LieDerivation.add_apply,LieDerivation.smul_apply,LieDerivation.add_apply,ad_apply,e,zero_add]
    have e : S.op j h = ⁅x,h⁆ + R h := by rw [g,hj,map_one,one_smul]
    refine ⟨S,h+R h,T.H.add_mem hh (preserve p.even.1 (a := 0) hh),?_⟩
    rw [add_assoc,add_comm (R h),← e]
    intro i
    simp only [Pi.zero_apply,map_zero,zero_smul]
    rw [map_add,S.commute i j,g,map_smul,← e,S.idem,double_zero k]
  obtain ⟨S,u,hu,gs⟩ := decomp
  have a0 := T.H.sub_mem ht hu
  have a1 : t-u ∈ P.N := P.even (b := 0) a0 (Or.inl rfl)
  have a2 : u+⁅x,h⁆ ∈ P.N := P.N.add_mem (P.even (b := 0) hu (Or.inl rfl))
    (P.lieN (P.even hx (Or.inr rfl)) (P.even (b := 0) hh (Or.inl rfl)))
  have e : t+⁅x,h⁆ = (t-u)+(u+⁅x,h⁆) := by abel
  rw [e] at sc ⊢
  exact m.nil_sum a1 a2 (nil_zero rank (nilH T) a0) (nil_zero rank (nilH S) gs) sc

variable (P)

/-- The action of the section on the other two weights. -/
def action : P.N →ₗ[k] End k P.W where
  toFun t := (ad k L t.val).toLinearMap.restrict (by
    intro v hv; change ad k L t.val v ∈ P.W; rw [ad_apply]; exact P.lieW t.2 hv)
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

variable {P}

omit [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L] in
theorem action_eq (t : P.N) (w : P.W) : (P.action t w).val = ⁅t.val,w.val⁆ := ad_apply _ _

omit [LieAlgebra.IsSimple k L] in
theorem shift (nilH : ∀ S : Frame k L 2, ¬S.Active) (ne : P.W ≠ ⊥) (D : P.N) :
    ∃ c : k, IsNilpotent (P.action D - c • LinearMap.id) := by
  have : Nontrivial P.W := Submodule.nontrivial_iff_ne_bot.mpr ne
  let A := P.action D
  obtain ⟨c,hc⟩ := End.exists_eigenvalue A
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  refine ⟨c,nil_of_spectrum _ ?_⟩
  intro x nx d e
  have g : A x = (d+c) • x := by
    change A x - c • x = _ at e
    rw [add_smul,← sub_eq_iff_eq_add]; exact e
  have z := P.single_W nilH D.2 x.2 v.2 (fun t => nx (Subtype.ext t))
    (fun t => hv.2 (Subtype.ext t)) (show ⁅D.val,x.val⁆ = (d+c) • x.val from (action_eq D _).symm.trans <| congrArg Subtype.val g)
    (show ⁅D.val,v.val⁆ = c • v.val from (action_eq D _).symm.trans <| congrArg Subtype.val hv.apply_eq_smul)
  exact add_eq_right.mp z

variable (P)

/-- Scalar action on W modulo V, expressed on representatives. -/
def scalars (V : Submodule k L) :
    Submodule k (End k P.W) where
  carrier := {A | ∃ c : k, ∀ x : P.W, (A x).val - c • x.val ∈ V}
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

variable {P}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

omit [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L] in
theorem action_lie (E F : P.N) :
    P.action ⟨⁅E.val,F.val⁆,P.lieN E.2 F.2⟩ = ⁅P.action E,P.action F⁆ := by
  ext x
  change (P.action _ x).val = (P.action E (P.action F x)).val - (P.action F (P.action E x)).val
  simp only [action_eq]; rw [leibniz_lie,add_sub_cancel_right]

omit [LieAlgebra.IsSimple k L] in
theorem strict (nilH : ∀ S : Frame k L 2, ¬S.Active) (ne : P.W ≠ ⊥) :
    StrictFamily (fun D : P.N => LieAlgebra.ad k (End k P.W) (P.action D)) := by
  let M := P.action
  apply engel_strict
  · exact ⟨0,by rw [map_zero,map_zero]⟩
  · exact fun E F => ⟨E+F,by rw [map_add,map_add]⟩
  · exact fun c E => ⟨c • E,by rw [map_smul,map_smul]⟩
  · exact fun E F => ⟨⟨⁅E.val,F.val⁆,P.lieN E.2 F.2⟩,by rw [action_lie,LieHom.map_lie]⟩
  intro D
  obtain ⟨c,n⟩ := shift nilH ne D
  have e : LieAlgebra.ad k (End k P.W) (M D - c • LinearMap.id) = LieAlgebra.ad k _ (M D) := by
    apply LinearMap.ext
    intro B
    have g : ⁅(LinearMap.id : End k P.W),B⁆ = 0 := sub_self B
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      LieAlgebra.ad_apply _ _ LinearMap.id,g,smul_zero,sub_zero]
  rw [← e]; exact LieAlgebra.ad_nilpotent_of_nilpotent n

omit [LieAlgebra.IsSimple k L] in
theorem TopFactor.scalar (m : P.TopFactor V) (nilH : ∀ S : Frame k L 2, ¬S.Active)
    (E : P.N) (comm : ∀ t ∈ P.N, ∀ z ∈ P.W, ⁅⁅E.val,t⁆,z⁆ ∈ V) : P.action E ∈ P.scalars V := by
  obtain ⟨c,n,hn⟩ := shift nilH (ne_bot_of_gt m.proper) E
  let N := (ad k L E.val).toLinearMap - c • (LinearMap.id : End k L)
  let U := P.W ⊓ V.comap N
  have ev (z : L) : N z = ⁅E.val,z⁆ - c • z := by change ad k L E.val z - _ = _; rw [ad_apply]; rfl
  have st : ∀ t ∈ P.N, ∀ z ∈ U, ⁅t,z⁆ ∈ U := by
    intro t ht z hz
    refine ⟨P.lieW ht hz.1,?_⟩
    have e : N ⁅t,z⁆ = ⁅⁅E.val,t⁆,z⁆ + ⁅t,N z⁆ := by
      rw [ev,ev,leibniz_lie,lie_sub,lie_smul]; abel
    change N ⁅t,z⁆ ∈ V
    rw [e]; exact V.add_mem (comm t ht z hz.1) (m.stable t ht _ hz.2)
  have le : V ≤ U := by
    intro z hz
    refine ⟨m.proper.le hz,?_⟩; change N z ∈ V; rw [ev]
    exact V.sub_mem (m.stable _ E.2 _ hz) (V.smul_mem c hz)
  have lt : V < U := by
    apply lt_of_le_not_ge le
    intro no
    let A := P.action E - c • LinearMap.id
    have drop (i : ℕ) (x : P.W) (g : ((A^i) x).val ∈ V) : x.val ∈ V := by
      induction i with
      | zero => rw [pow_zero] at g; exact g
      | succ i ih =>
        apply ih
        apply no; refine ⟨((A^i) x).2,?_⟩
        rw [pow_succ',mul_apply_eq_comp] at g; exact g
    apply m.proper.not_ge
    intro x hx
    exact drop n ⟨x,hx⟩ (by rw [show A^n = 0 from hn]; simp)
  have eq := m.maximal U inf_le_left st lt
  exact ⟨c,fun x => (show x.val ∈ U from eq.symm ▸ x.2).2⟩

/-- The section acts by scalars on every simple quotient of its odd part. -/
theorem TopFactor.all_scalar (m : P.TopFactor V) (rank : HasRank k L 2)
    (nilH : ∀ S : Frame k L 2, ¬S.Active) : range P.action ≤ P.scalars V := by
  by_contra fail
  have st := strict nilH (ne_bot_of_gt m.proper)
  have closed (E : P.N) (B) (hb : B ∈ range P.action) :
      LieAlgebra.ad k _ (P.action E) B ∈ range P.action := by
    obtain ⟨F,rfl⟩ := hb
    exact ⟨_,action_lie E F⟩
  obtain ⟨_,⟨E,rfl⟩,bad,comm⟩ := st.step closed fail
  have sc (x) (hx : x ∈ P.N) : ∃ c : k, ∀ z ∈ P.W, ⁅⁅E.val,x⁆,z⁆ - c • z ∈ V := by
    obtain ⟨c,hc⟩ := comm ⟨x,hx⟩
    refine ⟨c,fun z hz => ?_⟩
    have g := hc ⟨z,hz⟩
    rw [LieAlgebra.ad_apply,← action_lie,action_eq] at g
    rw [swap_lie k E.val x]; exact g
  apply bad
  apply m.scalar nilH E
  intro v hv z hz
  obtain ⟨t,ht,u,hu,rfl⟩ := P.decompN hv
  rw [lie_add,add_lie]
  obtain ⟨h,hh,x,hx,e⟩ := P.decompN E.2
  obtain ⟨r,hr⟩ := sc t (P.even (b := 0) ht (Or.inl rfl))
  obtain ⟨s,hs⟩ := sc u (P.even hu (Or.inr rfl))
  rw [← e,add_lie h x t,add_lie h x u]
  apply V.add_mem
  · apply m.mixed rank nilH (T.same_mem_H (a := 0) hh ht) hx ht (c := r) _ _ hz
    intro w hw; rw [← add_lie,e]; exact hr w hw
  · rw [add_comm ⁅h,u⁆,swap_lie k h u]
    apply m.mixed rank nilH (T.same_mem_H hx hu) hu hh (c := s) _ _ hz
    intro w hw; rw [swap_lie k u h,add_comm ⁅x,u⁆,← add_lie,e]; exact hs w hw

theorem TopFactor.value (m : P.TopFactor V) (rank : HasRank k L 2)
    (nilH : ∀ S : Frame k L 2, ¬S.Active) (hx : x ∈ P.N) :
    ∃ c : k, ∀ z ∈ P.W, ⁅x,z⁆ - c • z ∈ V := by
  obtain ⟨c,hc⟩ := m.all_scalar rank nilH (show P.action ⟨x,hx⟩ ∈ range P.action from ⟨_,rfl⟩)
  refine ⟨c,fun z hz => ?_⟩
  have g := hc ⟨z,hz⟩
  rw [action_eq] at g; exact g

theorem TopFactor.kill (m : P.TopFactor V) (rank : HasRank k L 2)
    (nilH : ∀ S : Frame k L 2, ¬S.Active) {h t : L} (ht : t ∈ T.H) (hx : x ∈ T.X a)
    (hh : h ∈ T.H) : ∀ z ∈ P.W, ⁅t+⁅x,h⁆,z⁆ ∈ V := by
  obtain ⟨_,sc⟩ := m.value rank nilH (P.N.add_mem (P.even (b := 0) ht (Or.inl rfl))
    (P.lieN (P.even hx (Or.inr rfl)) (P.even (b := 0) hh (Or.inl rfl))))
  exact m.mixed rank nilH ht hx hh sc

/-- A nonzero kernel forces the unique eigenvalue on W to be zero. -/
theorem TopFactor.singular (m : P.TopFactor V) (rank : HasRank k L 2)
    (nilH : ∀ S : Frame k L 2, ¬S.Active) (hx : x ∈ P.N) (hy : y ∈ P.W)
    (ny : y ≠ 0) (e : ⁅x,y⁆ = 0) : ∀ z ∈ P.W, ⁅x,z⁆ ∈ V := by
  let E : P.N := ⟨x,hx⟩
  let A := P.action E
  have nil : IsNilpotent A := by
    apply nil_of_spectrum
    intro v nv c ev
    exact P.single_W nilH hx v.2 hy (fun g => nv (Subtype.ext g)) ny
      ((action_eq E v).symm.trans (congrArg Subtype.val ev)) (by rw [e,zero_smul])
  obtain ⟨c,hc⟩ := m.value rank nilH hx
  by_cases zero : c = 0
  · intro z hz; simpa [zero] using hc z hz
  exfalso
  apply m.proper.not_ge
  have drop (i : ℕ) (v : P.W) (g : ((A^i) v).val ∈ V) : v.val ∈ V := by
    induction i with
    | zero => rw [pow_zero] at g; exact g
    | succ i ih =>
      apply ih
      rw [pow_succ',mul_apply_eq_comp] at g
      have h := V.sub_mem g (hc _ ((A^i) v).2)
      change (P.action E ((A^i) v)).val - (⁅E.val,((A^i) v).val⁆ - _) ∈ V at h
      rw [action_eq,sub_sub_cancel] at h
      simpa [inv_smul_smul₀ zero] using V.smul_mem c⁻¹ h
  obtain ⟨n,hn⟩ := nil
  intro z hz
  exact drop n ⟨z,hz⟩ (by rw [show A^n = 0 from hn]; simp)

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem TopFactor.misses (m : P.TopFactor V) (hb : b ≠ 0) (hba : b ≠ a) : ¬T.X b ≤ V := by
  intro le
  have nz : a+b ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) _ _ hba.symm
  apply m.proper.not_ge
  refine le_trans (P.cover hb hba nz (by simpa) (by simpa using P.ne)) (sup_le le ?_)
  exact T.mixed_span P.ne hb hba.symm V fun _ hx _ hy => m.stable _ (P.even hx (Or.inr rfl)) _ (le hy)

end Wall
end LieCharTwo.Frame
