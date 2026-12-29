import LieCharTwo.ActionRank

namespace LieCharTwo.IntrinsicRank

open Module LinearMap ActionRank

variable {k L M W U : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [LieRing M] [LieAlgebra k M] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

variable (χ : L →ₗ[k] W) (ξ : M →ₗ[k] U) (e : L ≃ₗ⁅k⁆ M)
  (h : ∀ x, χ x = 0 ↔ ξ (e x) = 0)

include h in
theorem rad_iff (x : L) : x ∈ rad χ ↔ e x ∈ rad ξ := by
  rw [mem_rad, mem_rad, e.surjective.forall]
  exact forall_congr' fun y => by rw [h, LieEquiv.map_lie]; rfl

def onRad (h : ∀ x, χ x = 0 ↔ ξ (e x) = 0) : rad χ ≃ₗ[k] rad ξ where
  toFun x := ⟨e x.val, (rad_iff χ ξ e h _).mp x.property⟩
  invFun y := ⟨e.symm y.val, (rad_iff χ ξ e h _).mpr (by simp)⟩
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

include h in
theorem kernel_iff (x : rad χ) : x ∈ ker (act χ) ↔ onRad χ ξ e h x ∈ ker (act ξ) := by
  rw [mem_ker_act, mem_ker_act, e.surjective.forall]
  exact forall_congr' fun y => by
    rw [rad_iff χ ξ e h, LieEquiv.map_lie]
    rfl

include h in
theorem invariants [FiniteDimensional k L] [FiniteDimensional k M] :
    finrank k L - finrank k (rad χ) = finrank k M - finrank k (rad ξ) ∧
      actionRank χ = actionRank ξ := by
  have d := (onRad χ ξ e h).finrank_eq
  have g : (ker (act χ)).map (onRad χ ξ e h).toLinearMap = ker (act ξ) := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext y
    change (onRad χ ξ e h).symm y ∈ ker (act χ) ↔ _
    rw [kernel_iff χ ξ e h, LinearEquiv.apply_symm_apply]
  have t := ((onRad χ ξ e h).ofSubmodules _ _ g).finrank_eq
  refine ⟨by rw [d, e.toLinearEquiv.finrank_eq], ?_⟩
  have u := finrank_range_add_finrank_ker (act χ)
  have v := finrank_range_add_finrank_ker (act ξ)
  unfold actionRank
  omega

def InnerSquare (x : L) : Prop := ∃ z : L, ∀ y : L, ⁅x, ⁅x, y⁆⁆ = ⁅z, y⁆

theorem inner_map {x : L} (hx : InnerSquare x) : InnerSquare (e x) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨e z, fun w => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective w
  change ⁅e x, ⁅e x, e y⁆⁆ = ⁅e z, e y⁆
  rw [← LieEquiv.map_lie, ← LieEquiv.map_lie, hz, LieEquiv.map_lie]

theorem inner_iff (x : L) : InnerSquare x ↔ InnerSquare (e x) := by
  exact ⟨inner_map e, fun hx => by simpa using inner_map e.symm hx⟩

include e in
theorem ordinary [FiniteDimensional k L] [FiniteDimensional k M]
    (hχ : ∀ x, χ x = 0 ↔ InnerSquare x) (hξ : ∀ x, ξ x = 0 ↔ InnerSquare x) :
    finrank k L - finrank k (rad χ) = finrank k M - finrank k (rad ξ) ∧
      actionRank χ = actionRank ξ :=
  invariants χ ξ e fun x => (hχ x).trans ((inner_iff e x).trans (hξ (e x)).symm)

variable [CharP k 2]

include k in
theorem twice (x : L) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : k => c • x) (CharTwo.add_self_eq_zero (1 : k))

def squareKernel (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] :
    Submodule k L where
  carrier := {x | InnerSquare x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z + w + ⁅x, y⁆, fun t => ?_⟩
    simp only [add_lie, lie_add, hz, hw]
    rw [leibniz_lie x y t]
    have ht := twice (k := k) ⁅y, ⁅x, t⁆⁆
    abel_nf at ht ⊢
    rw [ht]; abel
  smul_mem' := by
    rintro c x ⟨z, hz⟩
    exact ⟨c • c • z, fun t => by simp only [smul_lie, lie_smul, hz]⟩

theorem canonical (x : L) : (squareKernel k L).mkQ x = 0 ↔ InnerSquare x :=
  Submodule.Quotient.mk_eq_zero (squareKernel k L)

include e in
theorem intrinsic [FiniteDimensional k L] [FiniteDimensional k M] :
    actionRank (squareKernel k L).mkQ = actionRank (squareKernel k M).mkQ :=
  (ordinary _ _ e (canonical (k := k)) (canonical (k := k))).2

section Matrices

variable {m n F : Type*} [Finite m] [Field F]

omit [CharP k 2] in
theorem rank_le (f : k →+* F) (A : Matrix m n k) : (A.map f).rank ≤ A.rank := by
  classical
  let S := Submodule.span k (Set.range A.col)
  let b := Module.finBasis k S
  let B : Matrix m (Fin (finrank k S)) F := Matrix.of fun i j => f ((b j).val i)
  have sub : Submodule.span F (Set.range (A.map f).col) ≤ Submodule.span F (Set.range B.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let x : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    change (fun i => f (x.val i)) ∈ Submodule.span F (Set.range B.col)
    have hx : x ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
    clear_value x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp [show (fun _ : m => (0 : F)) = 0 from rfl]
    | add y z _ _ hy hz =>
      simpa only [Submodule.coe_add, Pi.add_apply, map_add, ← Pi.add_def] using add_mem hy hz
    | smul a y _ hy =>
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (f a) hy
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col A]
  apply (Submodule.finrank_mono sub).trans
  rw [Matrix.finrank_span_range_col]
  simpa only [Fintype.card_fin] using B.rank_le_card_width

omit [CharP k 2] in
theorem rank_equiv (f : k ≃+* F) (A : Matrix m n k) : (A.map f).rank = A.rank := by
  apply le_antisymm (rank_le f.toRingHom A)
  have g : (A.map f).map f.symm = A := by ext; simp
  have h : ((A.map f).map f.symm).rank ≤ (A.map f).rank := rank_le f.symm.toRingHom _
  rwa [g] at h

theorem rank_square [PerfectRing k 2] (A : Matrix m n k) :
    (A.map fun x => x ^ 2).rank = A.rank := rank_equiv (frobeniusEquiv k 2) A

variable [Fintype n] [Fintype m]

omit [CharP k 2] [Finite m] in
theorem lower {r : ℕ} (A : Matrix m n k) (B : Matrix (Fin r) m k) (C : Matrix n (Fin r) k)
    (h : B * A * C = 1) : r ≤ A.rank := by
  have t := (Matrix.rank_mul_le_left (B * A) C).trans (Matrix.rank_mul_le_right B A)
  simpa only [h, Matrix.rank_one, Fintype.card_fin] using t

omit [CharP k 2] [Finite m] [Fintype m] in
theorem upper {r : ℕ} (A : Matrix m n k) (D : Matrix m (Fin r) k) (G : Matrix (Fin r) n k)
    (h : D * G = A) : A.rank ≤ r := by
  rw [← h]
  simpa only [Fintype.card_fin] using (Matrix.rank_mul_le_left D G).trans D.rank_le_card_width

omit [CharP k 2] [Finite m] in
theorem split_rank (A : Matrix m n k) :
    ∃ (B : Matrix (Fin A.rank) m k) (C : Matrix n (Fin A.rank) k), B * A * C = 1 := by
  classical
  let T := A.mulVecLin
  have ha : A.rank = finrank k (range T) := A.finrank_range_mulVecLin.symm
  rw [ha]
  let b := (Module.finBasis k (range T)).equivFun
  obtain ⟨p, hp⟩ := (range T).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (range_rangeRestrict T)
  refine ⟨Matrix.toLin'.symm (b.toLinearMap.comp p),
    Matrix.toLin'.symm (s.comp b.symm.toLinearMap), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
    Matrix.mulVecLin_one]
  simp only [← Matrix.toLin'_apply', LinearEquiv.apply_symm_apply]
  rw [Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  change b (p ((range T).subtype (T.rangeRestrict (s (b.symm x))))) = x
  rw [show T.rangeRestrict (s (b.symm x)) = b.symm x from DFunLike.congr_fun hs _,
    show p ((range T).subtype (b.symm x)) = b.symm x from DFunLike.congr_fun hp _,
    LinearEquiv.apply_symm_apply]

omit [CharP k 2] [Finite m] in
theorem rank_extension (f : k →+* F) (A : Matrix m n k) : (A.map f).rank = A.rank := by
  obtain ⟨B, C, h⟩ := split_rank A
  apply le_antisymm (rank_le f A) (lower _ (B.map f) (C.map f) ?_)
  rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]

end Matrices

end LieCharTwo.IntrinsicRank
