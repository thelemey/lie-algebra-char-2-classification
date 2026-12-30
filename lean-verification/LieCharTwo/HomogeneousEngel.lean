import Mathlib

namespace LieCharTwo.HomogeneousEngel

open Module Submodule

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- Vectors killed by every word of the given length in adjoint operators from T. -/
def Z (k : Type*) [Field k] [LieAlgebra k L] (T : Set L) : ℕ → Submodule k L
  | 0 => ⊥
  | n+1 => ⨅ b : T, (Z k T n).comap (LieAlgebra.ad k L b.val)

variable {S T : Set L} {n : ℕ} {x y : L}

theorem step : x ∈ Z k T (n+1) ↔ ∀ b ∈ T, ⁅b,x⁆ ∈ Z k T n := by
  rw [Z,Submodule.mem_iInf]
  exact ⟨fun h a ha => h ⟨a,ha⟩,fun h b => h b.val b.property⟩

theorem inc : Z k T n ≤ Z k T (n+1) := by
  induction n with
  | zero => rw [Z]; exact bot_le
  | succ n ih => exact fun _ h => step.mpr (fun b hb => ih (step.mp h b hb))

theorem extend {P : Submodule k L} (h : ∀ b ∈ T, ⁅b,x⁆ ∈ P) (hy : y ∈ span k T) : ⁅y,x⁆ ∈ P := by
  induction hy using span_induction with
  | mem b hb => exact h b hb
  | zero => rw [zero_lie]; exact P.zero_mem
  | add a b _ _ ha hb => rw [add_lie]; exact P.add_mem ha hb
  | smul a b _ hb => rw [smul_lie]; exact P.smul_mem a hb

theorem normal (h : ∀ b ∈ T, ⁅b,x⁆ ∈ span k T) (hy : y ∈ Z k T n) : ⁅x,y⁆ ∈ Z k T n := by
  induction n generalizing y with
  | zero => rw [Z,Submodule.mem_bot] at hy; rw [hy,lie_zero]; exact Submodule.zero_mem _
  | succ n ih =>
    apply step.mpr
    intro b hb
    rw [leibniz_lie]
    exact Submodule.add_mem _ (extend (step.mp hy) (h b hb)) (ih (step.mp hy b hb))

variable (ts : T ⊆ S) (cl : ∀ a ∈ S, ∀ b ∈ S, ⁅a,b⁆ ∈ S)

include ts cl in
theorem outside (hy : y ∈ Z k T n) (a : y ∈ S) (b : y ∉ span k T) :
    ∃ x ∈ S, x ∉ span k T ∧ ∀ u ∈ T, ⁅u,x⁆ ∈ span k T := by
  induction n generalizing y with
  | zero => rw [Z,Submodule.mem_bot] at hy; exact (b (hy.symm ▸ Submodule.zero_mem _)).elim
  | succ n ih =>
    by_cases h : ∀ u ∈ T, ⁅u,y⁆ ∈ span k T
    · exact ⟨y,a,b,h⟩
    push Not at h
    obtain ⟨u,hu,e⟩ := h
    exact ih (step.mp hy u hu) (cl _ (ts hu) _ a) e

theorem both {P : Submodule k L} (h : ∀ a ∈ T, ∀ b ∈ T, ⁅a,⁅b,y⁆⁆ ∈ P)
    {a b : L} (ha : a ∈ span k T) (hb : b ∈ span k T) : ⁅a,⁅b,y⁆⁆ ∈ P := by
  apply extend _ ha
  intro u hu
  induction hb using span_induction with
  | mem v hv => exact h u hu v hv
  | zero => rw [zero_lie,lie_zero]; exact P.zero_mem
  | add v w _ _ a b => rw [add_lie,lie_add]; exact P.add_mem a b
  | smul a v _ hv => rw [smul_lie,lie_smul]; exact P.smul_mem a hv

theorem grow (h : ∀ b ∈ T, ⁅b,x⁆ ∈ span k T) (sq : ∀ z : L, ⁅x,⁅x,z⁆⁆ = 0)
    (cover : span k S ≤ span k (insert x T)) : Z k T n ≤ Z k S (2*n) := by
  induction n with
  | zero => rw [Z]; exact bot_le
  | succ n ih =>
    rw [Nat.mul_succ]
    intro z hz
    apply step.mpr
    intro b hb
    apply step.mpr
    intro a ha
    apply ih
    refine both ?_ (cover (subset_span ha)) (cover (subset_span hb))
    rintro u (rfl|hu) v (rfl|hv)
    · rw [sq]; exact Submodule.zero_mem _
    · exact normal h (step.mp hz v hv)
    · exact step.mp (normal h hz) u hu
    exact step.mp (inc (step.mp hz v hv)) u hu

theorem closed (h : ∀ a ∈ T, ∀ b ∈ T, ⁅a,b⁆ ∈ span k T) {a b : L}
    (ha : a ∈ span k T) (hb : b ∈ span k T) : ⁅a,b⁆ ∈ span k T := by
  apply extend _ ha
  intro u hu
  rw [← lie_skew]
  exact Submodule.neg_mem _ (extend (fun v hv => h v hv u hu) hb)

theorem larger (h : ∀ b ∈ T, ⁅b,x⁆ ∈ span k T) (t : ∀ a ∈ T, ∀ b ∈ T, ⁅a,b⁆ ∈ T)
    {a b : L} (ha : a ∈ span k (insert x T)) (hb : b ∈ span k (insert x T)) : ⁅a,b⁆ ∈ span k (insert x T) := by
  have le : span k T ≤ span k (insert x T) := span_mono (Set.subset_insert x T)
  refine closed ?_ ha hb
  rintro u (rfl|hu) v (rfl|hv)
  · rw [lie_self]; exact Submodule.zero_mem _
  · rw [← lie_skew]; exact Submodule.neg_mem _ (le (h v hv))
  · exact le (h u hu)
  exact le (subset_span (t u hu v hv))

variable [FiniteDimensional k L]

theorem bound {S : Set L} (cl : ∀ a ∈ S, ∀ b ∈ S, ⁅a,b⁆ ∈ S) (sq : ∀ a ∈ S, ∀ z : L, ⁅a,⁅a,z⁆⁆ = 0) : ∃ n, Z k S n = ⊤ := by
  classical
  by_cases z : span k S = ⊥
  · refine ⟨1,top_le_iff.mp (fun x _ => step.mpr (fun b hb => ?_))⟩
    have e : b ∈ span k S := subset_span hb
    rw [z,mem_bot] at e
    rw [e,zero_lie]; exact Submodule.zero_mem _
  let U := {m : ℕ | ∃ T : Set L, T ⊆ S ∧ (∀ a ∈ T, ∀ b ∈ T, ⁅a,b⁆ ∈ T) ∧
    span k T < span k S ∧ m = finrank k (span k T)}
  have finite : U.Finite := (Set.finite_Iic (finrank k (span k S))).subset (by
    rintro m ⟨T,_,_,h,rfl⟩
    exact Submodule.finrank_mono h.le)
  have init : U.Nonempty := ⟨_,∅,Set.empty_subset _,by simp,by rw [span_empty]; exact bot_lt_iff_ne_bot.mpr z,rfl⟩
  obtain ⟨_,⟨T,ts,t,lt,rfl⟩,max⟩ := Set.exists_max_image U id finite init
  obtain ⟨n,u⟩ := bound t (fun a ha => sq a (ts ha))
  obtain ⟨y,hy,ey⟩ : ∃ y ∈ S, y ∉ span k T := by
    by_contra! h
    exact lt.not_ge (span_le.mpr h)
  obtain ⟨x,hx,nx,h⟩ := outside (k := k) ts cl (n := n) (by rw [u]; trivial) hy ey
  let P := span k (insert x T)
  have cov : span k S ≤ P := by
    by_contra e
    let A : Set L := S ∩ ↑P
    have eq : span k A = P := by
      refine le_antisymm (span_le.mpr (fun _ ha => ha.2)) (span_mono ?_)
      exact fun _ ha => ⟨Set.insert_subset hx ts ha,subset_span ha⟩
    have a : span k T < P := lt_of_le_not_ge (span_mono (Set.subset_insert x T))
      (fun r => nx (r (subset_span (Set.mem_insert x T))))
    have b : P < span k S := lt_of_le_not_ge (span_mono (Set.insert_subset hx ts)) e
    have m : finrank k P ∈ U := ⟨A,Set.inter_subset_left,fun _ ha _ hb =>
      ⟨cl _ ha.1 _ hb.1,larger h t ha.2 hb.2⟩,eq.symm ▸ b,by rw [eq]⟩
    exact (finrank_lt_finrank_of_lt a).not_ge (max _ m)
  exact ⟨2*n,top_le_iff.mp (u ▸ grow (n := n) h (sq x hx) cov)⟩
termination_by finrank k (span k S)
decreasing_by exact finrank_lt_finrank_of_lt lt

include cl in
theorem nil (full : span k S = ⊤) (sq : ∀ a ∈ S, ∀ z : L, ⁅a,⁅a,z⁆⁆ = 0) : LieModule.IsNilpotent L L := by
  obtain ⟨n,h⟩ := bound (k := k) cl sq
  apply (LieModule.isNilpotent_iff_exists_ucs_eq_top k).mpr
  refine ⟨n,top_le_iff.mp (fun x hx => ?_)⟩
  clear hx
  have a : x ∈ Z k S n := by rw [h]; trivial
  clear h
  induction n generalizing x with
  | zero => rw [Z,mem_bot] at a; rw [a]; exact LieSubmodule.zero_mem _
  | succ n ih =>
    rw [LieSubmodule.ucs_succ]
    intro b
    exact ih _ (extend (step.mp a) (show b ∈ span k S by rw [full]; trivial))

end LieCharTwo.HomogeneousEngel
