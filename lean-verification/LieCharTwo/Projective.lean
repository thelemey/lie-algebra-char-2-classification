import LieCharTwo.Symplectic
import LieCharTwo.RootForms

namespace LieCharTwo.Sp8
open Model Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type*} [Field k] [CharP k 2] {i j : I}

abbrev G (k : Type*) [Field k] [CharP k 2] := ↥(alg k)

def root (i j : I) (h : i.1 ≠ j.1) : G k := ⟨R i j,second_le (Rsecond h)⟩
def tor (a b : Fin 4) : G k := ⟨H a b,second_le (Hsecond a b)⟩

theorem alt (x : G k) : Alt x.val := x.2.1

theorem comm (x y : G k) : (⁅x,y⁆ : G k).val = x.val*y.val-y.val*x.val := rfl

def Diag (x : G k) : Prop := ∀ i j : I, i ≠ j → x.val i j = 0

theorem tor_diag (a b : Fin 4) : Diag (tor a b : G k) := by
  intro i j h
  change (H a b : M k) i j = 0
  simp [H,Dentry,h]

theorem comm_diag {d : G k} (hd : Diag d) (x : G k) (i j : I) :
    (⁅d,x⁆ : G k).val i j = (d.val i i - d.val j j) * x.val i j := by
  rw [comm,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single j,sub_mul,mul_comm (x.val i j)]
  · intro l _ h; rw [hd _ _ h,mul_zero]
  · simp
  · intro l _ h; rw [hd _ _ (Ne.symm h),zero_mul]
  · simp

theorem tor_value (a b : Fin 4) (i : I) :
    (tor a b : G k).val i i = (if i.1 = a then 1 else 0) + (if i.1 = b then 1 else 0) := by
  change (H a b : M k) i i = _; simp [H,Dentry]

def side (a b : Fin 4) (i : I) := i.1 = a ∨ i.1 = b

/-- The diagonal of a pair of planes separates opposite sides. -/
theorem separate {a b : Fin 4} (h : a ≠ b) (e : ¬(side a b i ↔ side a b j)) (x : G k) :
    (⁅tor (k := k) a b,x⁆ : G k).val i j = x.val i j := by
  rw [comm_diag (tor_diag _ _),tor_value,tor_value,sub_eq_add_neg,neg]
  unfold side at e
  split_ifs <;> simp_all

/-- Projection to the diagonal by the two toral idempotents. -/
theorem isolate (U : LieIdeal k (G k)) {x : G k} (h : x ∈ U) :
    ∃ d ∈ U, Diag d ∧ ∀ i, d.val i i = x.val i i := by
  let r (a : Fin 4) (y : G k) := y - ⁅tor (k := k) a 3,y⁆
  have keep (a) (y : G k) (i j) : (r a y).val i j = y.val i j - (⁅tor (k := k) a 3,y⁆ : G k).val i j := rfl
  have st (a) (y : G k) (hy : y ∈ U) : r a y ∈ U := U.sub_mem hy (U.lie_mem hy)
  refine ⟨_,st 1 _ (st 0 _ h),?_,?_⟩
  · intro i j ne
    by_cases g : i.1 = j.1
    · have eq := (by decide : ∀ i j : I, i ≠ j → i.1 = j.1 → j = bar i) i j ne g
      rw [eq]; exact (alt _).2 i
    have cases : ∀ i j : I, i.1 ≠ j.1 → ¬(side 1 3 i ↔ side 1 3 j) ∨ ¬(side 0 3 i ↔ side 0 3 j) := by
      unfold side; decide
    rw [keep]
    rcases cases i j g with e | e
    · rw [separate (by decide : (1 : Fin 4) ≠ 3) e,sub_self]
    · rw [comm_diag (tor_diag _ _),keep,separate (by decide : (0 : Fin 4) ≠ 3) e,sub_self,mul_zero,sub_zero]
  · intro i; simp only [keep,comm_diag (tor_diag _ _),sub_self,zero_mul,sub_zero]

theorem diag_root {d : G k} (hd : Diag d) (h : i.1 ≠ j.1) :
    ⁅d,root (k := k) i j h⁆ = (d.val i i - d.val j j) • root (k := k) i j h := by
  apply Subtype.ext
  ext a b
  rw [comm_diag hd]
  change _ * (R i j : M k) a b = (d.val i i - d.val j j) • (R i j : M k) a b
  have diag (l) : d.val (bar l) (bar l) = d.val l l := ((alt d).1 l l).symm
  simp only [R,E,Matrix.add_apply,Matrix.single_apply,smul_eq_mul]
  split_ifs with g f u
  · obtain ⟨rfl,rfl⟩ := g; rfl
  · obtain ⟨rfl,rfl⟩ := g; rfl
  · obtain ⟨rfl,rfl⟩ := u; rw [diag,diag,sub_eq_add_neg,neg,sub_eq_add_neg,neg,add_comm]
  · simp

theorem generate (U : Submodule k (G k))
    (r : ∀ i j h, root i j h ∈ U) (t : ∀ a b, tor a b ∈ U) : ∀ x, x ∈ U := by
  let B (p : Coord) : G k := ⟨basisMat p,second_le (basis_mem p)⟩
  have m (p : Coord) : B p ∈ U := by
    cases p with
    | inl p => exact r _ _ (ne_of_lt p.2)
    | inr _ => exact t _ _
  intro x
  have e : (∑ p, readEntry x.val p • B p) = x := by
    apply Subtype.ext
    change (alg k).toSubmodule.subtype (∑ p, readEntry x.val p • B p) = x.val
    rw [map_sum]; simp only [map_smul]; exact expand x.2
  rw [← e]
  exact U.sum_mem fun i _ => U.smul_mem _ (m i)

theorem all_roots (U : LieIdeal k (G k)) (r : ∀ i j h, root i j h ∈ U) : U = ⊤ := by
  apply top_unique; intro x _
  apply generate U.toSubmodule r _ x
  intro a b
  by_cases e : a = b
  · subst b
    have g : (tor a a : G k) = 0 := by apply Subtype.ext; ext i j; exact twice _
    rw [g]; exact Submodule.zero_mem _
  have g : ⁅root (k := k) (a,0) (b,0) e,root (k := k) (b,0) (a,0) (Ne.symm e)⁆ = tor a b :=
    Subtype.ext (opposite (i := (a,0)) (j := (b,0)) e)
  rw [← g]; exact U.lie_mem (r _ _ _)

/-- A diagonal with two different entries generates all off-diagonal blocks.
A third plane handles pairs on which the two entries agree. -/
theorem flat {U : LieIdeal k (G k)} (proper : U ≠ ⊤) {x : G k} (hx : x ∈ U) (i j : I) :
    x.val i i = x.val j j := by
  obtain ⟨d,hd,dg,ev⟩ := isolate U hx
  rw [← ev,← ev]
  by_contra ne
  have direct (a b : I) (h : a.1 ≠ b.1) (g : d.val a a ≠ d.val b b) : root a b h ∈ U := by
    have m : ⁅root (k := k) a b h,d⁆ ∈ U := U.lie_mem hd
    rw [swap_lie k,diag_root dg] at m
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr g)] using U.smul_mem (d.val a a - d.val b b)⁻¹ m
  apply proper; apply all_roots
  intro a b h
  by_cases e : d.val a a = d.val b b
  · obtain ⟨l,u⟩ : ∃ l : I, d.val a a ≠ d.val l l := by
      by_cases g : d.val a a = d.val i i
      · exact ⟨j,g ▸ ne⟩
      · exact ⟨i,g⟩
    have v : d.val l l ≠ d.val b b := by rw [← e]; exact Ne.symm u
    have same (s t : I) (g : s.1 = t.1) : d.val s s = d.val t t := by
      rw [diag_eq (alt d).1 s,diag_eq (alt d).1 t,g]
    have al : a.1 ≠ l.1 := fun g => u (same _ _ g)
    have lb : l.1 ≠ b.1 := fun g => v (same _ _ g)
    have eq : ⁅root (k := k) a l al,root (k := k) l b lb⁆ = root a b h := Subtype.ext (chain al lb h)
    rw [← eq]; exact U.lie_mem (direct _ _ _ v)
  exact direct a b h e

omit [CharP k 2] in
theorem leftE (a b : I) (x : M k) (t : I) : (E a b * x : M k) t t = if a = t then x b t else 0 := by
  by_cases e : a = t <;> simp [Matrix.mul_apply,E,Matrix.single_apply,e,ite_mul]

omit [CharP k 2] in
theorem rightE (a b : I) (x : M k) (t : I) : (x * E a b : M k) t t = if b = t then x t a else 0 := by
  by_cases e : b = t <;> simp [Matrix.mul_apply,E,Matrix.single_apply,e,mul_ite]

theorem scalar_ideal {U : LieIdeal k (G k)} (proper : U ≠ ⊤) {x : G k} (hx : x ∈ U) :
    ∃ c : k, x.val = c • (1 : M k) := by
  refine ⟨x.val (0,0) (0,0),?_⟩
  ext i j; rw [Matrix.smul_apply,Matrix.one_apply]
  by_cases e : i = j
  · subst j; simpa using flat proper hx i (0,0)
  rw [ite_eq_right e,smul_zero]
  by_cases h : i.1 = j.1
  · rw [(by decide : ∀ i j : I, i ≠ j → i.1 = j.1 → j = bar i) i j e h]; exact (alt x).2 i
  obtain ⟨a,u,v⟩ := (by decide : ∀ b c : Fin 4, ∃ a : Fin 4, b ≠ a ∧ c ≠ a) i.1 j.1
  let l : I := (a,0)
  have t := flat proper (show ⁅root (k := k) j i (Ne.symm h),x⁆ ∈ U from U.lie_mem hx) i l
  change (R j i * x.val - x.val * R j i : M k) i i = (R j i * x.val - x.val * R j i : M k) l l at t
  simpa [R,add_mul,mul_add,leftE,rightE,Ne.symm e,show bar j ≠ i from diff (Ne.symm h),
    show bar i ≠ l from diff u,show bar j ≠ l from diff v,show i ≠ l from diff u,show j ≠ l from diff v] using t

abbrev Z (k : Type*) [Field k] [CharP k 2] := LieAlgebra.center k (G k)
abbrev Q (k : Type*) [Field k] [CharP k 2] := G k ⧸ Z k

def π : G k →ₗ⁅k⁆ Q k := (Z k).mkQ

theorem onto (k : Type*) [Field k] [CharP k 2] : Function.Surjective (π (k := k)) :=
  Submodule.Quotient.mk_surjective (Z k).toSubmodule

theorem zero_iff {x : G k} : π x = 0 ↔ x ∈ Z k := Submodule.Quotient.mk_eq_zero (Z k).toSubmodule

theorem scalar_central {x : G k} (c : k) (h : x.val = c • (1 : M k)) : x ∈ Z k := by
  apply (LieModule.mem_maxTrivSubmodule k _ _ x).mpr
  intro y; apply Subtype.ext; rw [comm,h,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]; rfl

theorem root_ne (h : i.1 ≠ j.1) : (root i j h : G k) ≠ 0 := by
  intro e
  have t : (R i j : M k) i j = 0 := congrArg (fun x : G k => x.val i j) e
  simp [R,E,show bar j ≠ i from diff h.symm] at t

theorem root_not_central (h : i.1 ≠ j.1) : (root i j h : G k) ∉ Z k := by
  intro e
  obtain ⟨a,u,v⟩ := (by decide : ∀ b c : Fin 4, ∃ a : Fin 4, a ≠ b ∧ a ≠ c) i.1 j.1
  let l : I := (a,0)
  have t := (LieModule.mem_maxTrivSubmodule k (G k) (G k) _).mp e (root l i u)
  have eq : ⁅root (k := k) l i u,root (k := k) i j h⁆ = root l j v := Subtype.ext (chain u h v)
  exact root_ne (k := k) (i := l) (j := j) v (eq.symm.trans t)

theorem central_scalar {x : G k} (h : x ∈ Z k) : ∃ c : k, x.val = c • (1 : M k) := by
  have p : Z k ≠ ⊤ := by
    intro e
    apply root_not_central (k := k) (i := (0,0)) (j := (1,0)) (by decide)
    rw [e]; trivial
  exact scalar_ideal p h

def unit (k : Type*) [Field k] [CharP k 2] : G k := by
  refine ⟨1,⟨?_,?_⟩,?_⟩
  · intro i j
    have g : bar j = bar i ↔ i = j := by revert i j; decide
    simp [Matrix.one_apply,g]
  · intro i; simp [Ne.symm (bn i)]
  · simp [half]
    rw [show (4 : k) = 2+2 by norm_num,twice]

theorem center_eq (k : Type*) [Field k] [CharP k 2] :
    (Z k).toSubmodule = Submodule.span k {unit k} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c,e⟩ := central_scalar (show x ∈ Z k from hx)
    exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext e.symm⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    exact scalar_central 1 (by rw [one_smul]; rfl)

theorem dim_Q (k : Type*) [Field k] [CharP k 2] : finrank k (Q k) = 26 := by
  have n : unit k ≠ 0 := fun h => one_ne_zero (show (1 : M k) = 0 from congrArg Subtype.val h)
  have dim : finrank k (Z k).toSubmodule = 1 := by rw [center_eq,finrank_span_singleton n]
  have e : finrank k (Q k) + finrank k (Z k).toSubmodule = finrank k (G k) :=
    Submodule.finrank_quotient_add_finrank _
  rw [dim,dim_alg] at e; omega

/-- The projective algebra is simple over every field of characteristic two. -/
theorem simple (k : Type*) [Field k] [CharP k 2] : LieAlgebra.IsSimple k (Q k) := by
  constructor
  · intro U
    by_cases h : LieIdeal.comap π U = ⊤
    · right; apply top_unique; intro z _
      obtain ⟨x,rfl⟩ := onto k z
      apply LieIdeal.mem_comap.mp; rw [h]; trivial
    · left; apply bot_unique; intro z hz
      obtain ⟨x,rfl⟩ := onto k z
      obtain ⟨c,e⟩ := scalar_ideal h (LieIdeal.mem_comap.mpr hz)
      rw [zero_iff.mpr (scalar_central c e)]; exact Submodule.zero_mem _
  · intro ab
    let i : I := (0,0)
    let l : I := (1,0)
    let j : I := (2,0)
    have r : ⁅root (k := k) i l (by decide),root (k := k) l j (by decide)⁆ = root i j (by decide) :=
      Subtype.ext (chain (by decide) (by decide) (by decide))
    apply root_not_central (k := k) (i := i) (j := j) (by decide)
    rw [← zero_iff,← r,LieHom.map_lie]
    exact ab.trivial _ _

attribute [local instance] simple

def model (k : Type*) [Field k] [CharP k 2] : Model k where
  V := Q k

theorem presentation (k : Type*) [Field k] [CharP k 2] : (model k).Symplectic26 := by
  change (model k).ModCenter (derivedSet (derivedSet (sp k)))
  rw [second_eq]
  obtain ⟨f,hf⟩ := (π (k := k)).toLinearMap.exists_extend (p := (alg k).toSubmodule)
  have fix (x : G k) : f x.val = π x := DFunLike.congr_fun hf x
  refine ⟨f,?_,?_,?_⟩
  · intro z
    obtain ⟨x,h⟩ := onto k z
    exact ⟨x,x.2,(fix x).trans h⟩
  · intro x hx y hy
    let a : G k := ⟨x,hx⟩
    let b : G k := ⟨y,hy⟩
    change f (⁅a,b⁆ : G k).val = ⁅f a.val,f b.val⁆
    rw [fix,fix,fix,LieHom.map_lie]
  · intro x hx
    let a : G k := ⟨x,hx⟩
    change f a.val = (0 : Q k) ↔ ∀ y ∈ alg k, x*y = y*x
    rw [fix,zero_iff]
    rw [show a ∈ Z k ↔ ∀ y : G k, ⁅y,a⁆ = 0 from LieModule.mem_maxTrivSubmodule k _ _ a]
    constructor
    · intro h y hy
      have g := congrArg Subtype.val (h (⟨y,hy⟩ : G k))
      exact (sub_eq_zero.mp (show y*x-x*y = 0 from g)).symm
    · intro h y
      exact Subtype.ext (sub_eq_zero.mpr (h y y.2).symm)

end LieCharTwo.Sp8
