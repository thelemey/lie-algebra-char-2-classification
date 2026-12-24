import LieCharTwo.Centralizer

namespace LieCharTwo.Frame
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a : Index 2} {x y : L} {V : Submodule k L}
  {D B : LieDerivation k L L}

theorem sq_add (D B : LieDerivation k L L) :
    square (D+B) = square D + square B + ⁅D,B⁆ := by
  ext v
  have hn := neg_eq_of_add_eq_zero_left (double_zero k (B (D v)))
  simp only [square_apply,LieDerivation.add_apply,LieDerivation.lie_apply,map_add,sub_eq_add_neg,hn]
  ac_rfl

theorem sq_ad (x y : L) :
    square (ad k L (x+y)) = square (ad k L x) + square (ad k L y) + ad k L ⁅x,y⁆ := by
  rw [map_add,sq_add,bracket_ad,ad_apply]

/-- The subspaces used below lie in one weight space and are stable under its squares. -/
structure RootStable (T : Frame k L 2) (a : Index 2) (V : Submodule k L) : Prop where
  sub : V ≤ T.X a
  sq : ∀ x ∈ T.X a, ∀ v ∈ V, square (ad k L x) v ∈ V

/-- The part of the centralizer preserving V. -/
def steady (T : Frame k L 2) (V : Submodule k L) : Submodule k (LieDerivation k L L) where
  carrier := {D | D ∈ T.C ∧ ∀ v ∈ V, D v ∈ V}
  zero_mem' := ⟨⟨(envelope k L).zero_mem,by simp⟩,fun v _ => by simp⟩
  add_mem' := by
    rintro D B ⟨⟨d,f⟩,g⟩ ⟨⟨b,h⟩,j⟩
    exact ⟨⟨(envelope k L).add_mem d b,fun i => by rw [lie_add,f i,h i,add_zero]⟩,
      fun v hv => V.add_mem (g _ hv) (j _ hv)⟩
  smul_mem' := by
    rintro r D ⟨⟨d,f⟩,g⟩
    exact ⟨⟨(envelope k L).smul_mem _ d,fun i => by rw [lie_smul,f i,smul_zero]⟩,
      fun v hv => V.smul_mem r (g _ hv)⟩

theorem steady_sq (h : D ∈ T.steady V) : square D ∈ T.steady V := by
  refine ⟨⟨square_mem h.1.1,fun i => ?_⟩,fun v hv => h.2 _ (h.2 _ hv)⟩
  rw [swap_lie k,square_bracket,swap_lie k D (T.op i),h.1.2 i,lie_zero]

theorem steady_lie (h : D ∈ T.steady V) (g : B ∈ T.steady V) : ⁅D,B⁆ ∈ T.steady V := by
  have e := steady_sq ((T.steady V).add_mem h g)
  rw [sq_add] at e
  exact ((T.steady V).add_mem_iff_right ((T.steady V).add_mem (steady_sq h) (steady_sq g))).mp e

theorem RootStable.own (s : T.RootStable a V) (hx : x ∈ T.X a) :
    square (ad k L x) ∈ T.steady V := ⟨square_central hx,s.sq x hx⟩

theorem RootStable.polar (s : T.RootStable a V) (hx : x ∈ T.X a) (hy : y ∈ T.X a) :
    ad k L ⁅x,y⁆ ∈ T.steady V := by
  have e := s.own ((T.X a).add_mem hx hy)
  rw [sq_ad] at e
  exact ((T.steady V).add_mem_iff_right ((T.steady V).add_mem (s.own hx) (s.own hy))).mp e

def small (T : Frame k L 2) (V : Submodule k L) := T.steady V ⊔ V.map (ad k L)

theorem RootStable.small_sq (s : T.RootStable a V) (h : D ∈ T.small V) :
    square D ∈ T.small V := by
  obtain ⟨B,hB,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  rw [sq_add,bracket_ad]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ((T.steady V).add_mem (steady_sq hB)
    (s.own (s.sub hv)))) (Submodule.mem_sup_right ⟨_,hB.2 _ hv,rfl⟩)

theorem tor_comm (T : Frame k L 2) (i j : Fin 2) : ⁅T.op i,T.op j⁆ = 0 := by
  ext v; rw [LieDerivation.lie_apply,T.commute,sub_self,LieDerivation.zero_apply]

theorem pick_bit (ha : a ≠ 0) : ∃ i, a i = 1 := by
  by_contra! h
  exact ha (funext fun i => (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ (h i))

/-- The correction for a single root vector, with two controlled values modulo V. -/
structure Switch (T : Frame k L 2) (a : Index 2) (V : Submodule k L) (x y : L)
    (R : LieDerivation k L L) : Prop where
  root : x ∈ T.X a
  even : R ∈ T.steady V
  zero : R x = 0
  pair : R y - x ∈ V
  eqn : square (ad k L x + R) = R

variable [FiniteDimensional k L] [IsAlgClosed k]

theorem RootStable.switch (s : T.RootStable a V) (ha : a ≠ 0) (hx : x ∈ T.X a)
    (pair : ⁅x,⁅x,y⁆⁆ - x ∈ V) : ∃ R, T.Switch a V x y R := by
  obtain ⟨i,hi⟩ := pick_bit ha
  let H := T.op i
  let X := ad k L x
  have idem : square H = H := by ext v; exact T.idem i v
  have hx1 : ⁅H,X⁆ = X := by
    have g : H x = scalar k (a i) • x := hx i
    rw [show X = ad k L x from rfl,bracket_ad,g,hi,map_one,one_smul]
  let P (A : LieDerivation k L L) := ∃ R ∈ T.steady V,
    A = H + (X + R) ∧ R x = 0 ∧ R y - x ∈ V
  have start : P (H + (X + square X)) := by
    refine ⟨_,s.own hx,rfl,by simp,?_⟩
    simpa only [X,square_apply,ad_apply] using pair
  have calcSq (R : LieDerivation k L L) (hr : R ∈ T.steady V) :
      square (H+(X+R)) = H + (X + square (X+R)) := by
    rw [sq_add,idem,lie_add,hx1,show ⁅H,R⁆ = 0 from hr.1.2 i,add_zero,add_assoc,add_comm (square _)]
  have step (A) (g : P A) (c : k) : P (A + c • (square A - A)) := by
    obtain ⟨R,hr,rfl,rx,ry⟩ := g
    have xr : ⁅X,R⁆ = 0 := by rw [swap_lie k,show X = ad k L x from rfl,bracket_ad,rx,map_zero]
    rw [calcSq R hr,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,sq_add X R,xr,add_zero]
    let F := square X + square R - R
    have fe : F ∈ T.steady V := (T.steady V).sub_mem ((T.steady V).add_mem (s.own hx) (steady_sq hr)) hr
    have fx : F x = 0 := by simp [F,LieDerivation.sub_apply,LieDerivation.add_apply,X,rx]
    have fy : F y ∈ V := by
      have g := hr.2 _ ry
      rw [map_sub,rx,sub_zero] at g
      have e : square X y - x ∈ V := by simpa [X] using pair
      have eq : F y = (square X y - x) + R (R y) - (R y - x) := by
        simp only [F,LieDerivation.sub_apply,LieDerivation.add_apply,square_apply]; abel
      rw [eq]; exact V.sub_mem (V.add_mem e g) ry
    refine ⟨R+c • F,(T.steady V).add_mem hr ((T.steady V).smul_mem _ fe),by rw [add_assoc,add_assoc],?_,?_⟩
    · rw [LieDerivation.add_apply,LieDerivation.smul_apply,rx,fx,smul_zero,add_zero]
    · rw [LieDerivation.add_apply,LieDerivation.smul_apply,add_sub_right_comm]; exact V.add_mem ry (V.smul_mem _ fy)
  obtain ⟨A,⟨R,hr,rfl,rx,ry⟩,id⟩ := toralize P start step
  have e : square (H+(X+R)) = H+(X+R) := by ext v; exact id v
  rw [calcSq R hr] at e
  exact ⟨R,hx,hr,rx,ry,add_left_cancel (add_left_cancel e)⟩

variable [LieAlgebra.IsSimple k L]

omit [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L] in
theorem Switch.comm (p : T.Switch a V x y D) (i : Fin 2) :
    ⁅T.op i, ad k L x + D⁆ = scalar k (a i) • ad k L x := by
  have h : T.op i x = scalar k (a i) • x := p.root i
  rw [lie_add,bracket_ad,h,map_smul,p.even.1.2 i,add_zero]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem Switch.frame (p : T.Switch a V x y D) (ha : a ≠ 0) (nx : x ≠ 0) :
    ∃ S : Frame k L 2, ∀ i, S.op i = T.op i + scalar k (a i) • (ad k L x + D) := by
  let U := ad k L x + D
  let f (i) := T.op i + scalar k (a i) • U
  have ef (i j) : ⁅T.op j,f i⁆ = scalar k (a i) • (scalar k (a j) • ad k L x) := by
    unfold f U; rw [lie_add,tor_comm,zero_add,lie_smul (R := k),p.comm]
  refine ⟨{ op := f, inside := ?_, independent := ?_, commute := ?_, idem := ?_ },fun i => rfl⟩
  · intro i
    exact (envelope k L).add_mem (T.inside i) ((envelope k L).smul_mem _
      ((envelope k L).add_mem (ad_mem _) p.even.1.1))
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg
    obtain ⟨j,hj⟩ := pick_bit ha
    have e : ⁅T.op j,∑ i, g i • f i⁆ = 0 := by rw [hg,lie_zero]
    rw [lie_sum] at e
    simp only [lie_smul (R := k),ef,hj,map_one,one_smul,smul_smul,← Finset.sum_smul] at e
    have ne : ad k L x ≠ 0 := fun h => nx (simple_ad_injective (k := k) (by rwa [map_zero]))
    have z := (smul_eq_zero.mp e).resolve_right ne
    simp only [f,smul_add,Finset.sum_add_distrib,smul_smul,← Finset.sum_smul,z,zero_smul,add_zero] at hg
    exact Fintype.linearIndependent_iff.mp T.independent g hg
  · intro i j v
    have h : ⁅f i,f j⁆ = 0 := by
      unfold f U
      rw [add_lie,lie_add,tor_comm,zero_add,lie_smul (R := k),p.comm,smul_lie (R := k),lie_add,
        swap_lie k (ad k L x + D) (T.op j),p.comm,lie_smul (R := k),lie_self,smul_zero,add_zero,smul_comm,double_zero k]
    have g := DFunLike.congr_fun h v
    rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at g
    exact sub_eq_zero.mp g
  · intro i v
    have h : square (f i) = f i := by
      have id : square (T.op i) = T.op i := by ext w; exact T.idem i w
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (a i) with e | e
      · simpa [f,e] using id
      · simp only [f,U,e,map_one,one_smul]
        rw [sq_add,id,p.comm,p.eqn,e,map_one,one_smul]; abel
    exact DFunLike.congr_fun h v

omit [LieAlgebra.IsSimple k L] in
/-- Lift an idempotent modulo the small subalgebra, keeping a second torus fixed. -/
theorem RootStable.lift (s : T.RootStable a V) (rank : HasRank k L 2) {S : Frame k L 2}
    (cen : square D ∈ S.C) (res : square D + D ∈ T.small V) :
    ∃ B ∈ Submodule.span k (Set.range S.op), B + D ∈ T.small V := by
  have ss (A : LieDerivation k L L) : square (square A + A) = square (square A) + square A := by
    rw [sq_add,square_bracket,lie_self,lie_zero,add_zero]
  let P (A : LieDerivation k L L) := A ∈ S.C ∧ A+D ∈ T.small V ∧ square A + A ∈ T.small V
  have init : P (square D) := ⟨cen,res,by rw [← ss]; exact s.small_sq res⟩
  have step (A) (g : P A) (c : k) : P (A + c • (square A - A)) := by
    obtain ⟨⟨he,hc⟩,hd,hf⟩ := g
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (double_zero k A)]
    let F := square A + A
    have e : ⁅A,c • F⁆ = 0 := by
      unfold F; rw [lie_smul (R := k),lie_add,swap_lie k A,square_bracket,lie_self,lie_zero,add_zero,smul_zero]
    have u : c • F ∈ T.small V := (T.small V).smul_mem _ hf
    refine ⟨⟨(envelope k L).add_mem he ((envelope k L).smul_mem _
      ((envelope k L).add_mem (square_mem he) he)),?_⟩,?_,?_⟩
    · intro i
      rw [lie_add,hc i,lie_smul (R := k),lie_add,hc i,swap_lie k (S.op i),square_bracket,
        swap_lie k A (S.op i),hc i,lie_zero,add_zero,smul_zero,zero_add]
    · rw [add_right_comm]; exact (T.small V).add_mem hd u
    · change square (A+c • F) + (A+c • F) ∈ T.small V
      rw [sq_add,e,add_zero,add_add_add_comm]
      exact (T.small V).add_mem hf ((T.small V).add_mem (s.small_sq u) u)
  obtain ⟨B,⟨hb,g,_⟩,e⟩ := toralize P init step
  exact ⟨B,maximal_span rank hb e,g⟩

/-- Two switches with opposite arrows x ↔ y modulo V force x to vanish modulo V.
The square of their sum centralizes the first switched frame. -/
theorem RootStable.no_pair (s : T.RootStable a V) (rank : HasRank k L 2) (ha : a ≠ 0)
    (hx : x ∈ T.X a) (hy : y ∈ T.X a) (xy : ⁅x,⁅x,y⁆⁆ - x ∈ V)
    (yx : ⁅y,⁅y,x⁆⁆ - y ∈ V) : x ∈ V := by
  by_contra nx
  obtain ⟨R,p⟩ := s.switch ha hx xy
  obtain ⟨Q,q⟩ := s.switch ha hy yx
  obtain ⟨S,hs⟩ := p.frame ha (fun h => nx (h ▸ V.zero_mem))
  let U := ad k L x + R
  let W := ad k L y + Q
  let A := U + W
  have err : square A + A = ad k L x + ad k L y + ⁅U,W⁆ := by
    change square (U+W) + (U+W) = _
    rw [sq_add,p.eqn,q.eqn]
    have e : U + W = ad k L x + ad k L y + (R+Q) := by unfold U W; abel
    rw [e,add_comm (R+Q),add_add_add_comm, double_zero k,add_zero,add_comm]
  have cen : square A ∈ S.C := by
    have g : A ∈ envelope k L := (envelope k L).add_mem
      ((envelope k L).add_mem (ad_mem _) p.even.1.1) ((envelope k L).add_mem (ad_mem _) q.even.1.1)
    refine ⟨square_mem g,fun i => ?_⟩
    have e : ⁅S.op i,A⁆ = scalar k (a i) • (square A + A) := by
      rw [err,hs,add_lie,smul_lie (R := k)]
      change ⁅T.op i,U + W⁆ + _ • ⁅U,U + W⁆ = _
      rw [lie_add,p.comm,q.comm,lie_add,lie_self,zero_add,smul_add,smul_add]
    rw [swap_lie k,square_bracket,swap_lie k A (S.op i),e,lie_smul (R := k),lie_add,
      swap_lie k A (square A),square_bracket,lie_self,lie_zero,add_zero,smul_zero]
  have res : square A + A ∈ T.small V := by
    have e : square A + A = (ad k L ⁅x,y⁆ + ⁅R,Q⁆) + ad k L ((R y-x)+(Q x-y)) := by
      rw [err]
      unfold U W
      rw [add_lie,lie_add,lie_add,bracket_ad,ad_apply,swap_lie k (ad k L x) Q,bracket_ad,
        bracket_ad,map_add,map_sub,map_sub]
      simp only [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (double_zero k (ad k L x)),
        neg_eq_of_add_eq_zero_left (double_zero k (ad k L y))]
      abel
    rw [e]; exact Submodule.add_mem _
      (Submodule.mem_sup_left ((T.steady V).add_mem (s.polar hx hy) (steady_lie p.even q.even)))
      (Submodule.mem_sup_right ⟨_,V.add_mem p.pair q.pair,rfl⟩)
  obtain ⟨B,hB,g⟩ := s.lift rank cen res
  obtain ⟨i,hi⟩ := pick_bit ha
  have span (D) (hD : D ∈ Submodule.span k (Set.range S.op)) :
      ∃ c : k, ⁅T.op i,D⁆ = c • ad k L x := by
    induction hD using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j,rfl⟩ := hu
      exact ⟨scalar k (a j),by rw [hs,lie_add,tor_comm,zero_add,lie_smul (R := k),p.comm,hi,map_one,one_smul]⟩
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨c,hc⟩ := hu
      obtain ⟨d,hd⟩ := hv
      exact ⟨c+d,by rw [lie_add,hc,hd,add_smul]⟩
    | smul r u _ hu =>
      obtain ⟨c,hc⟩ := hu
      exact ⟨r*c,by rw [lie_smul (R := k),hc,mul_smul]⟩
  obtain ⟨c,hc⟩ := span B hB
  obtain ⟨F,hF,_,⟨v,hv,rfl⟩,e⟩ := Submodule.mem_sup.mp g
  have he := congrArg (fun G : LieDerivation k L L => ⁅T.op i,G⁆) e
  have ve : T.op i v = scalar k (a i) • v := s.sub hv i
  change ⁅T.op i,F + ad k L v⁆ = ⁅T.op i,B + (U + W)⁆ at he
  rw [lie_add,hF.1.2 i,zero_add,bracket_ad,ve,lie_add,hc,lie_add,p.comm,q.comm,hi,map_one,one_smul,
    one_smul,one_smul,← map_smul,← map_add,← map_add] at he
  have mem := p.even.2 _ hv
  rw [simple_ad_injective (k := k) he,map_add,map_smul,map_add,p.zero,smul_zero,zero_add,zero_add] at mem
  exact nx ((V.sub_mem mem p.pair) |> fun h => by simpa using h)

end LieCharTwo.Frame
