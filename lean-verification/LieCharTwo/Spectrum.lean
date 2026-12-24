import LieCharTwo.Frame

namespace LieCharTwo.Frame
open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {n : ℕ} {T : Frame k L n} {D : LieDerivation k L L}

theorem maximal_span (rank : HasRank k L n) (h : D ∈ T.C) (e : ∀ x, D (D x) = D x) :
    D ∈ Submodule.span k (Set.range T.op) := by
  by_contra hn
  have comm (i) (x : L) : T.op i (D x) = D (T.op i x) := by
    have g := DFunLike.congr_fun (h.2 i) x
    rw [LieDerivation.lie_apply, LieDerivation.zero_apply] at g
    exact sub_eq_zero.mp g
  let S : Frame k L (n+1) := {
    op := Fin.cons D T.op
    inside := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using h.1
      | succ i => simpa using T.inside i
    independent := T.independent.finCons hn
    commute := by
      intro i j x
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · exact (comm _ _).symm
      · exact comm _ _
      · exact T.commute _ _ _
    idem := by
      intro i x
      cases i using Fin.cases with
      | zero => simpa using e x
      | succ i => simpa using T.idem i x }
  exact Nat.not_succ_le_self n (rank.2 _ ⟨S⟩)

variable [IsAlgClosed k] [FiniteDimensional k L]

/-- Idempotent correction inside any family stable under the indicated updates. -/
theorem toralize (P : LieDerivation k L L → Prop) (start : P D)
    (step : ∀ A, P A → ∀ s : k, P (A + s • (square A - A))) :
    ∃ B, P B ∧ ∀ z, B (B z) = B z := by
  classical
  let err (B : LieDerivation k L L) := (square B - B).toLinearMap
  have ex : ∃ m, ∃ B, P B ∧ finrank k (LinearMap.range (err B)) = m := ⟨_,D,start,rfl⟩
  obtain ⟨A,ha,dim⟩ := Nat.find_spec ex
  refine ⟨A,ha,?_⟩
  intro z
  by_contra hn
  let U := LinearMap.range (err A)
  have eval (v : L) : err A v = A (A v) - A v := rfl
  have comm (v : L) : err A (A v) = A (err A v) := by rw [eval,eval,map_sub]
  have st : ∀ u ∈ U, A.toLinearMap u ∈ U := by rintro _ ⟨v,rfl⟩; exact ⟨A v,comm v⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr (by
    intro hu
    exact hn (sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hu _ ⟨z,rfl⟩)))
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (A.toLinearMap.restrict st)
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  obtain ⟨w,hw⟩ := v.2
  have eig : A v = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  obtain ⟨s,hs⟩ : ∃ s : k, 1 + s*c + s*(c + s*(c*c-c)) = s := by
    by_cases g : c = 1
    · refine ⟨1,?_⟩
      rw [g,one_mul,one_mul,sub_self,mul_zero,add_zero,← two_mul,
        show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_add]
    · exact ⟨(1-c)⁻¹,by have nz := sub_ne_zero.mpr (Ne.symm g); field_simp; ring⟩
  let B := A + s • (square A - A)
  have q (u : L) : B u = A u + s • err A u := rfl
  have onKer (u : L) (g : err A u = 0) : B u = A u := by rw [q,g,smul_zero,add_zero]
  have pb : P B := step A ha s
  have lt : LinearMap.ker (err A) < LinearMap.ker (err B) := by
    apply lt_of_le_not_ge
    · intro u hu
      have g : err A u = 0 := hu
      change B (B u) - B u = 0
      rw [onKer u g,onKer (A u) (by rw [comm,g,map_zero])]; exact g
    · intro le
      apply hv.2
      apply Subtype.ext
      rw [← hw]
      apply le (x := w)
      change B (B w) - B w = 0
      have av : A (A w) = A w + v.val := by rw [← hw,eval]; abel
      have bv : B v = (c + s*(c*c-c)) • v.val := by
        rw [q,eval,eig,map_smul,eig,add_smul,mul_smul,sub_smul,mul_smul]
      rw [q w,hw,map_add,map_smul,bv,q (A w),comm,hw,eig,av,
        add_assoc (A w),add_assoc (A w),smul_smul,smul_smul,sub_eq_zero]
      congr 1
      nth_rw 1 [← one_smul k v.val]
      rw [← add_smul, ← add_smul,hs]
  have g := Submodule.finrank_lt_finrank_of_lt lt
  have l := (err A).finrank_range_add_finrank_ker
  have r := (err B).finrank_range_add_finrank_ker
  have u : Nat.find ex ≤ finrank k (LinearMap.range (err B)) := Nat.find_min' ex ⟨B,pb,rfl⟩
  omega

/-- Separate two eigenvectors by a toral element, without Jordan decomposition.
Maximize the kernel of D² − D under operations fixing the two prescribed values. -/
theorem separate (h : D ∈ T.C) {x y : L} (hx : D x = 0) (hy : D y = y) :
    ∃ B ∈ T.C, B x = 0 ∧ B y = y ∧ ∀ z, B (B z) = B z := by
  let P (B : LieDerivation k L L) := B ∈ T.C ∧ B x = 0 ∧ B y = y
  obtain ⟨B,⟨hb,bx,by'⟩,id⟩ := toralize P (D := D) ⟨h,hx,hy⟩ (by
    rintro A ⟨ha,ax,ay⟩ s
    let err (B : LieDerivation k L L) := (square B - B).toLinearMap
    have eval (v : L) : err A v = A (A v) - A v := rfl
    let B := A + s • (square A - A)
    have q (u : L) : B u = A u + s • err A u := rfl
    refine ⟨⟨(envelope k L).add_mem ha.1 ((envelope k L).smul_mem _
      ((envelope k L).sub_mem (square_mem ha.1) ha.1)),?_⟩,?_,?_⟩
    · intro i
      have g (v : L) : T.op i (A v) = A (T.op i v) := by
        have u := DFunLike.congr_fun (ha.2 i) v
        rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at u
        exact sub_eq_zero.mp u
      ext v
      rw [LieDerivation.lie_apply, q, q, eval, eval, map_add, map_smul, map_sub, g, g, g,
        sub_self, LieDerivation.zero_apply]
    · rw [q,eval,ax,map_zero]; simp
    · rw [q,eval,ay,ay]; simp)
  exact ⟨B,hb,bx,by',id⟩

/-- On a nonzero joint weight, every centralizing derivation in the envelope
has at most one eigenvalue for a maximal frame. This works in all ranks. -/
theorem single (rank : HasRank k L n) (h : D ∈ T.C) {a : Index n} (ha : a ≠ 0)
    {x y : L} (hx : x ∈ T.X a) (hy : y ∈ T.X a) (nx : x ≠ 0) (ny : y ≠ 0)
    {c d : k} (ex : D x = c • x) (ey : D y = d • y) : c = d := by
  by_contra ne
  obtain ⟨i,hi⟩ : ∃ i, a i = 1 := by
    by_contra! no
    exact ha (funext fun i => (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ (no i))
  let A := (d-c)⁻¹ • (D - c • T.op i)
  have cen : A ∈ T.C := by
    refine ⟨(envelope k L).smul_mem _ ((envelope k L).sub_mem h.1
      ((envelope k L).smul_mem _ (T.inside i))),?_⟩
    intro j
    ext v
    have g : T.op j (D v) = D (T.op j v) := by
      have u := DFunLike.congr_fun (h.2 j) v
      rw [LieDerivation.lie_apply,LieDerivation.zero_apply] at u
      exact sub_eq_zero.mp u
    simp only [LieDerivation.lie_apply, A, LieDerivation.smul_apply, LieDerivation.sub_apply,
      map_smul, map_sub, g, T.commute j i, sub_self, LieDerivation.zero_apply]
  have ax : A x = 0 := by simp [A,LieDerivation.smul_apply,LieDerivation.sub_apply,ex,hx i,hi]
  have ay : A y = y := by
    rw [show A y = (d-c)⁻¹ • (D y - c • T.op i y) from rfl,ey,show T.op i y = scalar k (a i) • y from hy i,hi,map_one,one_smul,
      ← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ne))]
  obtain ⟨B,hB,bx,by',id⟩ := separate cen ax ay
  have same : ∃ t : k, B x = t • x ∧ B y = t • y := by
    have mem := maximal_span rank hB id
    clear bx by' id hB
    induction mem using Submodule.span_induction with
    | mem u hu => obtain ⟨j,rfl⟩ := hu; exact ⟨_,hx j,hy j⟩
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨r,r1,r2⟩ := hu
      obtain ⟨s,s1,s2⟩ := hv
      exact ⟨r+s,by simp [LieDerivation.add_apply,r1,r2,s1,s2,add_smul]⟩
    | smul s u _ hu =>
      obtain ⟨r,r1,r2⟩ := hu
      exact ⟨s*r,by simp [LieDerivation.smul_apply,r1,r2,mul_smul]⟩
  obtain ⟨t,t1,t2⟩ := same
  have ht := (smul_eq_zero.mp (t1.symm.trans bx)).resolve_right nx
  exact ny (by rw [← by',t2,ht,zero_smul])

end LieCharTwo.Frame
