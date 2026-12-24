import LieCharTwo.Models

namespace LieCharTwo.Sp8
open Model Module LinearMap
variable {k : Type*} [Field k] [CharP k 2]

abbrev I := SpIndex
abbrev M := Mat8

def bar (i : I) : I := (i.1,1-i.2)

@[simp] theorem bb (i : I) : bar (bar i) = i := by simp [bar]
@[simp] theorem bf (i : I) : (bar i).1 = i.1 := rfl
@[simp] theorem bn (i : I) : bar i ≠ i := by revert i; decide

def J (k : Type*) [Field k] : M k :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0

def sp (k : Type*) [Field k] : Set (M k) := {x | x.transpose * J k + J k * x = 0}

def Sym (x : M k) : Prop := ∀ i j, x i j = x (bar j) (bar i)
def Alt (x : M k) : Prop := Sym x ∧ ∀ i, x i (bar i) = 0

theorem twice (a : k) : a+a = 0 := by
  rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

theorem neg (a : k) : -a = a := neg_eq_of_add_eq_zero_left (twice a)

theorem mem_sp {x : M k} : x ∈ sp k ↔ Sym x := by
  have p (i j : I) : J k i j = if j = bar i then 1 else 0 := by
    have g : ∀ i j : I, i.1 = j.1 ∧ i.2 ≠ j.2 ↔ j = bar i := by decide
    simp [J,g]
  have entry (i j : I) : (x.transpose * J k + J k * x) i j = x (bar j) i + x (bar i) j := by
    have q (t : I) : J k t j = if t = bar j then 1 else 0 := by
      rw [p]; simp only [(by decide : ∀ a b : I, a = bar b ↔ b = bar a) j t]
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    simp [q,p i,ite_mul,mul_ite]
  constructor
  · intro h i j
    have z := entry (bar i) j
    rw [show x.transpose * J k + J k * x = 0 from h,Matrix.zero_apply,bb] at z
    exact (neg _).symm.trans (neg_eq_of_add_eq_zero_left z.symm)
  · intro h
    change x.transpose * J k + J k * x = 0
    ext i j; rw [entry,h (bar j) i,bb,twice,Matrix.zero_apply]

def flip : I ≃ I := ⟨bar,bar,bb,bb⟩

variable {x y : M k}

omit [CharP k 2] in
theorem rev (hx : Sym x) (hy : Sym y) (i j : I) : (x*y) i j = (y*x) (bar j) (bar i) := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv flip _ _ fun t => ?_
  rw [hx i t,hy t j,mul_comm]; rfl

theorem comm_alt (hx : Sym x) (hy : Sym y) : Alt (x*y-y*x) := by
  constructor
  · intro i j
    rw [Matrix.sub_apply,Matrix.sub_apply,rev hx hy i j,rev hy hx i j,sub_eq_add_neg,neg,
      sub_eq_add_neg,neg,add_comm]
  · intro i; rw [Matrix.sub_apply,rev hx hy,bb,sub_self]

theorem first {x : M k} (h : x ∈ derivedSet (sp k)) : Alt x := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    exact comm_alt (mem_sp.mp hu) (mem_sp.mp hv)
  | zero => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | add u v _ _ a b =>
    exact ⟨fun i j => by rw [Matrix.add_apply,Matrix.add_apply,a.1 i j,b.1 i j],
      fun i => by rw [Matrix.add_apply,a.2,b.2,add_zero]⟩
  | smul r u _ a =>
    exact ⟨fun i j => by rw [Matrix.smul_apply,Matrix.smul_apply,a.1 i j],
      fun i => by rw [Matrix.smul_apply,a.2,smul_zero]⟩

def half (x : M k) : k := ∑ i : Fin 4, x (i,0) (i,0)

/-- The diagonal half-trace of a commutator is the full trace of xy.
Reflection pairs off all nonzero terms of the latter. -/
theorem half_comm (hx : Alt x) (hy : Alt y) : half (x*y-y*x) = 0 := by
  have e : half (x*y-y*x) = ∑ i : I, (x*y) i i := by
    unfold half
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two,Matrix.sub_apply,sub_eq_add_neg,neg,rev hy.1 hx.1]; rfl
  rw [e]
  simp only [Matrix.mul_apply]
  rw [← Fintype.sum_prod_type' (fun i j => x i j * y j i)]
  refine Finset.sum_involution (fun p _ => (bar p.2,bar p.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro p _; rw [hx.1 p.1 p.2,hy.1 p.2 p.1,twice]
  · intro p _ h g
    have a : bar p.1 = p.2 := congrArg Prod.snd g
    exact h (by rw [← a,hx.2,zero_mul])
  · intro p _; simp

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The 27-dimensional algebra before taking the central quotient. -/
def alg (k : Type*) [Field k] [CharP k 2] : LieSubalgebra k (M k) where
  carrier := {x | Alt x ∧ half x = 0}
  zero_mem' := ⟨⟨fun _ _ => rfl,fun _ => rfl⟩,by simp [half]⟩
  add_mem' := by
    rintro u v ⟨a,b⟩ ⟨c,d⟩
    refine ⟨⟨fun i j => by rw [Matrix.add_apply,Matrix.add_apply,a.1 i j,c.1 i j],
      fun i => by rw [Matrix.add_apply,a.2,c.2,add_zero]⟩,?_⟩
    simpa [half,Finset.sum_add_distrib] using congrArg₂ (· + ·) b d
  smul_mem' := by
    rintro r u ⟨a,b⟩
    refine ⟨⟨fun i j => by rw [Matrix.smul_apply,Matrix.smul_apply,a.1 i j],
      fun i => by rw [Matrix.smul_apply,a.2,smul_zero]⟩,?_⟩
    simpa [half,Finset.mul_sum] using congrArg (r * ·) b
  lie_mem' := fun a b => ⟨comm_alt a.1.1 b.1.1,half_comm a.1 b.1⟩

theorem second_le {x : M k} (h : x ∈ derivedSet (derivedSet (sp k))) : x ∈ alg k := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    exact ⟨comm_alt (first hu).1 (first hv).1,half_comm (first hu) (first hv)⟩
  | zero => exact (alg k).zero_mem
  | add _ _ _ _ a b => exact (alg k).add_mem a b
  | smul r _ _ a => exact (alg k).smul_mem r a

def E (i j : I) : M k := Matrix.single i j 1

def R (i j : I) : M k := E i j + E (bar j) (bar i)

def H (a b : Fin 4) : M k := R (a,0) (a,0) + R (b,0) (b,0)

omit [CharP k 2] in
@[simp] theorem prodE (i j s t : I) : (E i j : M k) * E s t = if j = s then E i t else 0 := by
  unfold E; split_ifs with h
  · subst s; rw [Matrix.single_mul_single_same,one_mul]
  exact Matrix.single_mul_single_of_ne _ _ _ _ h _

omit [CharP k 2] in
theorem diff {i j : I} (h : i.1 ≠ j.1) : i ≠ j := fun e => h (congrArg Prod.fst e)

omit [CharP k 2] in
theorem Rsp (i j : I) : Sym (R i j : M k) := by
  intro a b
  have p (s t : I) : s = bar t ↔ bar s = t := ⟨fun h => by rw [h,bb],fun h => by rw [← h,bb]⟩
  simp only [R,E,Matrix.add_apply,Matrix.single_apply,p,bb]
  simp only [and_comm,add_comm]

omit [CharP k 2] in
theorem Esp (i : I) : Sym (E i (bar i) : M k) := by
  intro a b
  have q : i = a ∧ bar i = b ↔ i = bar b ∧ bar i = bar a := by
    constructor
    · rintro ⟨rfl,rfl⟩; simp
    · rintro ⟨rfl,h⟩; simp only [bb] at h; rw [h,bb]; simp
  simp only [E,Matrix.single_apply,q]

variable {i j l : I}

theorem Rfirst (h : i.1 ≠ j.1) : (R i j : M k) ∈ derivedSet (sp k) := by
  refine Submodule.subset_span ⟨E i (bar i),mem_sp.mpr (Esp i),R (bar i) j,mem_sp.mpr (Rsp _ _),?_⟩
  have u : bar i ≠ bar j := diff h
  simp [R,mul_add,add_mul,u,diff h.symm,sub_eq_add_neg,show ∀ x : M k, -x=x by intro x; ext a b; exact neg _]

theorem chain (h : i.1 ≠ l.1) (g : l.1 ≠ j.1) (f : i.1 ≠ j.1) :
    (R i l : M k)*R l j - R l j * R i l = R i j := by
  have n : ∀ x : M k, -x=x := by intro x; ext a b; exact neg _
  simp [R,mul_add,add_mul,sub_eq_add_neg,n,diff f.symm,
    show l ≠ bar j from diff g,show bar i ≠ l from diff h,show bar i ≠ bar j from diff f,
    show j ≠ bar l from diff g.symm,show bar l ≠ i from diff h.symm]

omit [CharP k 2] in
theorem Rdiag (i : I) : (R i i : M k) = R (i.1,0) (i.1,0) := by
  obtain ⟨i,t⟩ := i
  fin_cases t
  · rfl
  · exact add_comm (E (i,1) (i,1)) (E (i,0) (i,0))

theorem opposite (h : i.1 ≠ j.1) :
    (R i j : M k)*R j i - R j i * R i j = H i.1 j.1 := by
  unfold H; rw [← Rdiag i,← Rdiag j]
  have n : ∀ x : M k, -x=x := by intro x; ext a b; exact neg _
  simp [R,mul_add,add_mul,sub_eq_add_neg,n,show i ≠ bar j from diff h,show bar i ≠ j from diff h,
    show j ≠ bar i from diff h.symm,show bar j ≠ i from diff h.symm]; abel

omit [CharP k 2] in
theorem nil (h : i.1 ≠ j.1) : (R i j : M k) * R i j = 0 := by
  simp [R,mul_add,add_mul,diff h.symm,show bar i ≠ bar j from diff h,show j ≠ bar j from (bn j).symm]

def second (k : Type*) [Field k] : Submodule k (M k) :=
  Submodule.span k {z | ∃ x ∈ derivedSet (sp k), ∃ y ∈ derivedSet (sp k), z = x*y-y*x}

theorem Rsecond (h : i.1 ≠ j.1) : (R i j : M k) ∈ second k := by
  obtain ⟨a,u,v⟩ := (by decide : ∀ b c : Fin 4, ∃ a : Fin 4, b ≠ a ∧ a ≠ c) i.1 j.1
  let r : I := (a,0)
  exact Submodule.subset_span ⟨R i r,Rfirst u,R r j,Rfirst v,(chain (l := r) u v h).symm⟩

theorem Hsecond (a b : Fin 4) : (H a b : M k) ∈ second k := by
  by_cases h : a = b
  · subst b
    have g : (H a a : M k) = 0 := by ext i j; exact twice _
    rw [g]; exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨R (a,0) (b,0),Rfirst h,R (b,0) (a,0),Rfirst (Ne.symm h),
    (opposite (i := (a,0)) (j := (b,0)) h).symm⟩

abbrev P := {p : I × I // p.1.1 < p.2.1}
abbrev Coord := P ⊕ Fin 3

def basisMat : Coord → M k
  | .inl p => R p.val.1 p.val.2
  | .inr a => H a.castSucc 3

theorem basis_mem (p : Coord) : (basisMat p : M k) ∈ second k := by
  cases p with
  | inl p => exact Rsecond (ne_of_lt p.2)
  | inr _ => exact Hsecond _ _

omit [CharP k 2] in
theorem Dentry (a : Fin 4) (i j : I) : (R (a,0) (a,0) : M k) i j =
    if i = j ∧ i.1 = a then 1 else 0 := by
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  fin_cases u <;> fin_cases v <;> simp [R,E,Matrix.single_apply,bar,eq_comm] <;> split_ifs <;> grind

omit [CharP k 2] in
theorem Rzero (h : i.1 ≠ j.1) (u : I) : (R i j : M k) u u = 0 := by
  simp only [R,E,Matrix.add_apply,Matrix.single_apply]
  split_ifs <;> simp_all; grind [bf]

omit [Field k] [CharP k 2] in
/-- The diagonal of each plane is determined by one scalar. -/
theorem diag_eq (h : Sym x) (i : I) : x i i = x (i.1,0) (i.1,0) := by
  obtain ⟨i,u⟩ := i; fin_cases u
  · rfl
  · exact h (i,1) (i,1)

def readEntry : M k →ₗ[k] Coord → k where
  toFun x p := match p with
    | .inl u => x u.val.1 u.val.2
    | .inr i => x (i.castSucc,0) (i.castSucc,0)
  map_add' _ _ := by ext i; cases i <;> rfl
  map_smul' _ _ := by ext i; cases i <;> rfl

omit [CharP k 2] in
theorem read_basis (p q : Coord) : readEntry (basisMat p : M k) q = if p = q then 1 else 0 := by
  rcases p with p | a <;> rcases q with q | b
  · have g : ¬(bar p.val.2 = q.val.1 ∧ bar p.val.1 = q.val.2) := by
      rintro ⟨e,f⟩
      have u := q.2
      rw [← e,← f,bf,bf] at u; exact (not_lt_of_ge p.2.le) u
    change R p.val.1 p.val.2 q.val.1 q.val.2 = _
    simp only [R,E,Matrix.add_apply,Matrix.single_apply,ite_eq_right g,add_zero]
    simp only [Sum.inl.injEq,Subtype.ext_iff,Prod.ext_iff]
  · change R p.val.1 p.val.2 (b.castSucc,0) (b.castSucc,0) = _
    rw [Rzero (ne_of_lt p.2)]; simp
  · change H a.castSucc 3 q.val.1 q.val.2 = _
    simp [H,Dentry,diff (ne_of_lt q.2)]
  · change H a.castSucc 3 (b.castSucc,0) (b.castSucc,0) = _
    simp [H,Dentry,show b.castSucc ≠ (3 : Fin 4) from (by decide : ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4)) b,eq_comm]

omit [CharP k 2] in
theorem read_sum (c : Coord → k) : readEntry (∑ p, c p • (basisMat p : M k)) = c := by
  ext q
  cases q <;> simp [map_sum,Finset.sum_apply,read_basis]

theorem detect (hx : x ∈ alg k) (g : readEntry x = 0) : x = 0 := by
  have h : Alt x ∧ half x = 0 := hx
  have above (i j : I) (e : i.1 < j.1) : x i j = 0 := congrFun g (.inl ⟨(i,j),e⟩)
  have d (a : Fin 3) : x (a.castSucc,0) (a.castSucc,0) = 0 := congrFun g (.inr a)
  have d0 : x (0,0) (0,0) = 0 := d 0
  have d1 : x (1,0) (1,0) = 0 := d 1
  have d2 : x (2,0) (2,0) = 0 := d 2
  have d3 := h.2
  simp [half,Fin.sum_univ_succ,d0,d1,d2] at d3
  ext i j; rw [Matrix.zero_apply]
  rcases lt_trichotomy i.1 j.1 with e | e | e
  · exact above i j e
  · rcases (by decide : ∀ i j : I, i.1 = j.1 → j = i ∨ j = bar i) _ _ e with rfl | rfl
    · rw [diag_eq h.1.1]
      generalize j.1 = a; fin_cases a; exact d0; exact d1; exact d2; exact d3
    · exact h.1.2 i
  · rw [h.1.1 i j]; exact above _ _ e

theorem sum_mem (c : Coord → k) : (∑ p, c p • (basisMat p : M k)) ∈ second k :=
  (second k).sum_mem fun p _ => (second k).smul_mem _ (basis_mem p)

theorem expand (hx : x ∈ alg k) : (∑ p, readEntry x p • basisMat p) = x := by
  apply sub_eq_zero.mp
  apply detect ((alg k).sub_mem (second_le (sum_mem _)) hx)
  rw [map_sub,read_sum,sub_self]

/-- The subalgebra described by entries is exactly sp₈⁽²⁾. -/
theorem second_eq (k : Type*) [Field k] [CharP k 2] : derivedSet (derivedSet (sp k)) = (alg k : Set (M k)) := by
  ext x
  refine ⟨second_le,fun hx => ?_⟩
  rw [← expand (show x ∈ alg k from hx)]
  exact sum_mem _

theorem dim_alg (k : Type*) [Field k] [CharP k 2] : finrank k (alg k) = 27 := by
  let f := (readEntry (k := k)).comp (alg k).toSubmodule.subtype
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x e => Subtype.ext (detect x.2 e)
  have sur : Function.Surjective f := fun c => ⟨⟨_,second_le (sum_mem c)⟩,read_sum c⟩
  have g := (LinearEquiv.ofBijective f ⟨inj,sur⟩).finrank_eq
  rw [Module.finrank_pi] at g
  exact g.trans (by decide)

end LieCharTwo.Sp8
