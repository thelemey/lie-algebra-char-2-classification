import LieCharTwo.Envelope
import LieCharTwo.ChainClassification

namespace LieCharTwo.OuterSquares
open Module LinearMap Submodule Chains
variable (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

abbrev E := ↥(envelope k L)

def inner : Submodule k (E k L) := (LinearMap.range (ad k L)).comap
  (envelope k L).toSubmodule.subtype

abbrev C := E k L ⧸ inner k L

def sq (D : E k L) : E k L := ⟨square D.val,square_mem D.property⟩

theorem bracket (D B : E k L) : ⁅D,B⁆ ∈ inner k L := envelope_bracket_inner D.property B.val

noncomputable def phi : E k L →ₛₗ[frobenius k 2] C k L where
  toFun D := (inner k L).mkQ (sq k L D)
  map_add' D B := by
    have g : sq k L (D+B) = sq k L D + sq k L B + ⁅D,B⁆ := by
      apply Subtype.ext
      change square (D.val+B.val) = square D.val + square B.val + ⁅D.val,B.val⁆
      have hn (z : L) : -z = z := neg_eq_of_add_eq_zero_left (double_zero k z)
      ext x; simp [LieDerivation.lie_apply,sub_eq_add_neg,hn]; abel
    rw [g,map_add,map_add,show (inner k L).mkQ ⁅D,B⁆ = 0 from Quotient.mk_eq_zero _ |>.mpr (bracket k L D B),add_zero]
  map_smul' a D := by
    have g : sq k L (a • D) = (a*a) • sq k L D := by
      apply Subtype.ext
      change square (a • D.val) = (a*a) • square D.val
      ext x; simp [mul_smul]
    rw [g,map_smul,_root_.frobenius_def,pow_two]

variable [PerfectRing k 2]

noncomputable def N := (inner k L).map (phi k L)

/-- Note 162 (4). The quotient kills exactly the first squares. -/
noncomputable def psi : C k L →ₛₗ[frobenius k 2] (C k L ⧸ N k L) :=
  (inner k L).liftQ ((N k L).mkQ.comp (phi k L)) (by
    intro D h
    exact (Quotient.mk_eq_zero _).mpr (mem_map_of_mem h))

theorem lift (D : E k L) :
    psi k L ((inner k L).mkQ D) = (N k L).mkQ ((inner k L).mkQ (sq k L D)) := rfl

noncomputable abbrev stage := level (N k L).mkQ (psi k L)

theorem stable (j : ℕ) (h : stage k L (j+1) ≤ stage k L j) : stage k L j = ⊤ := by
  have z (x : E k L) (a : x ∈ inner k L) : (inner k L).mkQ x ∈ stage k L j := by
    rw [show (inner k L).mkQ x = 0 from (Quotient.mk_eq_zero _).mpr a]; exact zero_mem _
  have all (D : LieDerivation k L L) (g : Generated D) :
      (inner k L).mkQ ⟨D,g⟩ ∈ stage k L j := by
    induction g with
    | base x =>
      have a : (⟨ad k L x,ad_mem x⟩ : E k L) ∈ inner k L := ⟨x,rfl⟩
      exact z _ a
    | @add D B d b u v =>
      change (inner k L).mkQ (⟨D,d⟩ + ⟨B,b⟩) ∈ _
      rw [map_add]; exact add_mem u v
    | @smul r D d u =>
      change (inner k L).mkQ (r • (⟨D,d⟩ : E k L)) ∈ _
      rw [map_smul]; exact (stage k L j).smul_mem _ u
    | @bracket D B d b _ _ =>
      have a := bracket k L ⟨D,d⟩ ⟨B,b⟩
      exact z _ a
    | @sq D d u => exact h ⟨_,u,lift k L ⟨D,d⟩⟩
  apply top_unique
  intro z _
  obtain ⟨D,rfl⟩ := (inner k L).mkQ_surjective z
  exact all D.val D.property

variable [FiniteDimensional k L]

theorem exhaustive : stage k L (finrank k (C k L)) = ⊤ := by
  by_contra no
  have lb (j) (hj : j ≤ finrank k (C k L)) : j ≤ finrank k (stage k L j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have s : stage k L j < stage k L (j+1) := by
        refine lt_of_le_not_ge (increasing _ _ (Nat.le_succ j)) (fun e => ?_)
        exact no (exhausted (stable k L j e) (by omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (finrank_lt_finrank_of_lt s))
  apply no
  apply eq_of_le_of_finrank_eq le_top
  rw [finrank_top]
  exact le_antisymm (finrank_le _) (lb _ le_rfl)

noncomputable def parts := lengths (width (N k L).mkQ (psi k L))

theorem sum_parts : (∑ i ∈ Finset.range (finrank k (N k L)), parts k L i) = finrank k (C k L) := by
  have t := sum_lengths (N k L).mkQ_surjective (exhaustive k L)
  rw [ker_mkQ] at t; exact t

theorem dim_stage (j : ℕ) :
    finrank k (stage k L j) = ∑ i ∈ Finset.range (finrank k (N k L)), min j (parts k L i) := by
  have t := dimension (N k L).mkQ_surjective (exhaustive k L) j
  rw [ker_mkQ] at t; exact t

section Maps
variable {k L} {M : Type*} [LieRing M] [LieAlgebra k M]

omit [FiniteDimensional k L] [PerfectRing k 2] in
theorem transport (f : L ≃ₗ⁅k⁆ M) {D : LieDerivation k L L} (h : Generated D) :
    ∃ B : LieDerivation k M M, Generated B ∧ ∀ x, B (f x) = f (D x) := by
  induction h with
  | base x => exact ⟨_,.base (f x),fun y => by rw [ad_apply,ad_apply,LieEquiv.map_lie]⟩
  | add _ _ u v =>
    obtain ⟨E,hE,e⟩ := u
    obtain ⟨F,hF,g⟩ := v
    exact ⟨_,.add hE hF,fun x => by simp [e,g]⟩
  | smul r _ u =>
    obtain ⟨E,hE,e⟩ := u
    exact ⟨_,.smul r hE,fun x => by simp [e]⟩
  | bracket _ _ u v =>
    obtain ⟨E,hE,e⟩ := u
    obtain ⟨F,hF,g⟩ := v
    exact ⟨_,.bracket hE hF,fun x => by simp [LieDerivation.lie_apply,e,g]⟩
  | sq _ u =>
    obtain ⟨E,hE,e⟩ := u
    exact ⟨_,.sq hE,fun x => by simp [e]⟩

omit [FiniteDimensional k L] [PerfectRing k 2] in
theorem conjugate (f : L ≃ₗ⁅k⁆ M) :
    ∃ e : E k L ≃ₗ[k] E k M, ∀ D x, (e D).val (f x) = f (D.val x) := by
  choose B hB g using fun D : E k L => transport f (D:=D.val) D.property
  have extf (a b : LieDerivation k M M) (h : ∀ x, a (f x) = b (f x)) : a = b := by
    apply LieDerivation.ext; intro z; obtain ⟨x,rfl⟩ := f.surjective z; exact h x
  let e : E k L →ₗ[k] E k M := {
    toFun := fun D => ⟨B D,hB D⟩
    map_add' := by
      intro D A; apply Subtype.ext; apply extf; intro x
      change B (D+A) (f x) = (B D + B A) (f x)
      rw [g,LieDerivation.add_apply,g,g]; exact map_add f _ _
    map_smul' := by
      intro r D; apply Subtype.ext; apply extf; intro x
      change B (r • D) (f x) = (r • B D) (f x)
      rw [g,LieDerivation.smul_apply,g]; exact map_smul f r _ }
  have i : Function.Injective e := by
    intro D A h
    apply Subtype.ext; apply LieDerivation.ext; intro x; apply (show Function.Injective f from f.injective)
    rw [← g,← g,show B D = B A from congrArg Subtype.val h]
  have s : Function.Surjective e := by
    intro A
    obtain ⟨D,h,d⟩ := transport f.symm (D:=A.val) A.property
    refine ⟨⟨D,h⟩,Subtype.ext (extf _ _ ?_)⟩
    intro x; change B ⟨D,h⟩ (f x) = _
    rw [g]; simpa using congrArg f (d (f x))
  exact ⟨LinearEquiv.ofBijective e ⟨i,s⟩,g⟩

omit [FiniteDimensional k L] [PerfectRing k 2] [CharP k 2] in
theorem factor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (S : Submodule k V) (T : Submodule k W) (e : V ≃ₗ[k] W) (h : ∀ x, x ∈ S ↔ e x ∈ T) :
    ∃ t : (V ⧸ S) ≃ₗ[k] (W ⧸ T), ∀ z, t (S.mkQ z) = T.mkQ (e z) := by
  apply descend S.mkQ_surjective T.mkQ_surjective e
  · rw [ker_mkQ]; exact fun x hx => (Quotient.mk_eq_zero _).mpr ((h x).mp hx)
  · rw [ker_mkQ]; intro x hx
    exact (Quotient.mk_eq_zero _).mpr ((h _).mpr (by simpa))

omit [FiniteDimensional k L] in
theorem invariant (f : L ≃ₗ⁅k⁆ M) :
    Chains.Iso (N k L).mkQ (psi k L) (N k M).mkQ (psi k M) := by
  obtain ⟨e,g⟩ := conjugate f
  have inn (D : E k L) : D ∈ inner k L ↔ e D ∈ inner k M := by
    change (∃ x, ad k L x = D.val) ↔ ∃ y, ad k M y = (e D).val
    constructor
    · rintro ⟨x,h⟩; refine ⟨f x,?_⟩
      apply LieDerivation.ext; intro z; obtain ⟨y,rfl⟩ := f.surjective z
      change ad k M (f x) (f y) = (e D).val (f y)
      rw [g,← h,ad_apply,ad_apply,LieEquiv.map_lie]
    · rintro ⟨z,h⟩; obtain ⟨x,rfl⟩ := f.surjective z
      refine ⟨x,?_⟩; apply LieDerivation.ext; intro y
      apply (show Function.Injective f from f.injective)
      rw [← g,← h,ad_apply,ad_apply,LieEquiv.map_lie]; rfl
  obtain ⟨t,t0⟩ := factor _ _ e inn
  have phiEq (D : E k L) : t (phi k L D) = phi k M (e D) := by
    have a : e (sq k L D) = sq k M (e D) := by
      apply Subtype.ext; apply LieDerivation.ext; intro z
      obtain ⟨x,rfl⟩ := f.surjective z
      change (e (sq k L D)).val (f x) = (e D).val ((e D).val (f x))
      rw [g,g,g]; rfl
    exact (t0 _).trans (congrArg (inner k M).mkQ a)
  have nh (x) : x ∈ N k L ↔ t x ∈ N k M := by
    constructor
    · rintro ⟨D,h,rfl⟩; exact ⟨e D,(inn D).mp h,(phiEq D).symm⟩
    · rintro ⟨B,h,r⟩; obtain ⟨D,rfl⟩ := e.surjective B
      exact ⟨D,(inn D).mpr h,t.injective ((phiEq D).trans r)⟩
  obtain ⟨u,u0⟩ := factor _ _ t nh
  refine ⟨t,u,u0,?_⟩
  intro x; obtain ⟨D,rfl⟩ := (inner k L).mkQ_surjective x
  rw [t0,lift,lift,u0]
  exact congrArg (N k M).mkQ (phiEq D)

omit [FiniteDimensional k L] in
theorem parts_invariant (f : L ≃ₗ⁅k⁆ M) : parts k L = parts k M :=
  congrArg lengths (preserve (invariant f))

end Maps

end LieCharTwo.OuterSquares
