import LieCharTwo.Models
import LieCharTwo.RootForms

namespace LieCharTwo.PSL
open Model Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k : Type*} [Field k] {n : ℕ}

abbrev I (n : ℕ) := Fin (n+3)
abbrev M (k : Type*) (n : ℕ) := Matrix (I n) (I n) k

def alg (k : Type*) [Field k] (n : ℕ) : LieSubalgebra k (M k n) where
  toSubmodule := ker (Matrix.traceLinearMap (I n) k k)
  lie_mem' := by
    intro x y _ _
    change Matrix.trace (x*y-y*x) = 0
    rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

abbrev G (k : Type*) [Field k] (n : ℕ) := ↥(alg k n)
variable {i j l : I n}

def E (i j : I n) : M k n := Matrix.single i j 1

theorem tr (i j : I n) : (E i j : M k n).trace = if i = j then 1 else 0 := by
  change (∑ a, (E i j : M k n) a a) = _
  rw [Finset.sum_eq_single i]
  · simp [E,Matrix.single_apply,eq_comm]
  · intro l _ ne; simp [E,Ne.symm ne]
  · simp

def root (i j : I n) (h : i ≠ j) : G k n := ⟨E i j,by change Matrix.trace (E i j : M k n) = 0; rw [tr,ite_eq_right h]⟩
def tor (i j : I n) : G k n := ⟨E i i - E j j,by change Matrix.trace (E i i - E j j : M k n) = 0; simp [tr]⟩

theorem comm (x y : G k n) : (⁅x,y⁆ : G k n).val = x.val*y.val-y.val*x.val := rfl

def Diag (x : G k n) : Prop := ∀ i j : I n, i ≠ j → x.val i j = 0

theorem tor_diag (a b : I n) : Diag (tor a b : G k n) := by
  intro i j h
  change (E a a - E b b : M k n) i j = 0
  simp [E,Matrix.single_apply]; split_ifs <;> grind

theorem comm_diag {d : G k n} (hd : Diag d) (x : G k n) (i j : I n) :
    (⁅d,x⁆ : G k n).val i j = (d.val i i - d.val j j) * x.val i j := by
  rw [comm,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single j,sub_mul,mul_comm (x.val i j)]
  · intro l _ h; rw [hd _ _ h,mul_zero]
  · simp
  · intro l _ h; rw [hd _ _ (Ne.symm h),zero_mul]
  · simp

theorem tor_value (a b i : I n) :
    (tor a b : G k n).val i i = (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  change (E a a - E b b : M k n) i i = _; simp [E,Matrix.single_apply,eq_comm]

theorem dim_alg (k : Type*) [Field k] (n : ℕ) : finrank k (G k n) + 1 = (n+3)^2 := by
  let t := Matrix.traceLinearMap (I n) k k
  have sur : Function.Surjective t := by
    intro c
    refine ⟨c • E 0 0,?_⟩
    rw [map_smul]; change c * Matrix.trace (E 0 0 : M k n) = c; simp [tr]
  have g := t.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top,finrank_self] at g
  change finrank k (ker t) + 1 = _
  rw [add_comm,g]; simp [I,pow_two,Module.finrank_matrix]

theorem generate (U : Submodule k (G k n))
    (r : ∀ i j h, root i j h ∈ U) (t : ∀ a b, tor a b ∈ U) : ∀ x, x ∈ U := by
  let p : M k n →ₗ[k] M k n := LinearMap.id - (Matrix.traceLinearMap (I n) k k).smulRight (E 0 0)
  have fix (x : M k n) : p x = x - x.trace • E 0 0 := rfl
  let V := U.map (alg k n).toSubmodule.subtype
  have m (i j : I n) : p (E i j) ∈ V := by
    rw [fix,tr]; split_ifs with h
    · subst j; rw [one_smul]; exact ⟨_,t i 0,rfl⟩
    rw [zero_smul,sub_zero]; exact ⟨_,r i j h,rfl⟩
  intro x
  have g : p x.val ∈ V := by
    rw [Matrix.matrix_eq_sum_single x.val,map_sum]
    apply V.sum_mem; intro i _; rw [map_sum]; apply V.sum_mem; intro j _
    have e : Matrix.single i j (x.val i j) = x.val i j • E i j := by simp [E]
    rw [e,map_smul]; exact V.smul_mem _ (m i j)
  rw [fix,show x.val.trace = 0 from x.2,zero_smul,sub_zero] at g
  obtain ⟨y,hy,e⟩ := g
  exact (show y = x from Subtype.ext e) ▸ hy

theorem chain (ij : i ≠ j) (jl : j ≠ l) (il : i ≠ l) :
    ⁅root (k := k) i j ij,root (k := k) j l jl⁆ = root i l il := by
  apply Subtype.ext
  change (E i j * E j l - E j l * E i j : M k n) = E i l
  simp [E,Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ il.symm]

theorem third (i j : I n) : ∃ l : I n, i ≠ l ∧ j ≠ l := by
  by_contra! h
  have g := h ⟨0,by omega⟩
  have f := h ⟨1,by omega⟩
  have t := h ⟨2,by omega⟩
  simp only [Ne,Fin.ext_iff] at g f t
  omega

variable [CharP k 2]

theorem twice (a : k) : a+a = 0 := by
  rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

theorem neg (a : k) : -a = a := neg_eq_of_add_eq_zero_left (twice a)

def idx (n : ℕ) (i : Fin 2) : I n := ⟨i.val,by omega⟩
def z (n : ℕ) : I n := ⟨2,by omega⟩
def side (t : Fin 2) (i : I n) := i = idx n t ∨ i = z n

theorem sep (hn : n ≤ 1) (i j : I n) (h : i ≠ j) :
    ¬(side 1 i ↔ side 1 j) ∨ ¬(side 0 i ↔ side 0 j) := by
  revert i j
  interval_cases n <;> unfold side idx z I <;> decide

theorem separate {t : Fin 2} (e : ¬(side t i ↔ side t j)) (x : G k n) :
    (⁅tor (k := k) (idx n t) (z n),x⁆ : G k n).val i j = x.val i j := by
  have h : idx n t ≠ z n := by simp [idx,z,Fin.ext_iff]; omega
  rw [comm_diag (tor_diag _ _),tor_value,tor_value]
  unfold side at e
  simp only [sub_eq_add_neg,neg]
  split_ifs <;> simp_all

theorem isolate (hn : n ≤ 1) (U : LieIdeal k (G k n)) {x : G k n} (h : x ∈ U) :
    ∃ d ∈ U, Diag d ∧ ∀ i, d.val i i = x.val i i := by
  let r (a : Fin 2) (y : G k n) := y - ⁅tor (k := k) (idx n a) (z n),y⁆
  have keep (a) (y : G k n) (i j) : (r a y).val i j = y.val i j - (⁅tor (k := k) (idx n a) (z n),y⁆ : G k n).val i j := rfl
  have st (a) (y : G k n) (hy : y ∈ U) : r a y ∈ U := U.sub_mem hy (U.lie_mem hy)
  refine ⟨_,st 1 _ (st 0 _ h),?_,?_⟩
  · intro i j ne
    rw [keep]
    rcases sep hn i j ne with e | e
    · rw [separate e,sub_self]
    · rw [comm_diag (tor_diag _ _),keep,separate e,sub_self,mul_zero,sub_zero]
  · intro i; simp only [keep,comm_diag (tor_diag _ _),sub_self,zero_mul,sub_zero]

omit [CharP k 2] in
theorem diag_root {d : G k n} (hd : Diag d) (h : i ≠ j) :
    ⁅d,root (k := k) i j h⁆ = (d.val i i - d.val j j) • root (k := k) i j h := by
  apply Subtype.ext
  ext a b
  rw [comm_diag hd]
  change _ * (E i j : M k n) a b = (d.val i i - d.val j j) • (E i j : M k n) a b
  simp only [E,Matrix.single_apply,smul_eq_mul]
  split_ifs with g
  · obtain ⟨rfl,rfl⟩ := g; rfl
  · simp

omit [CharP k 2] in
theorem all_roots (U : LieIdeal k (G k n)) (r : ∀ i j h, root i j h ∈ U) : U = ⊤ := by
  apply top_unique; intro x _
  apply generate U.toSubmodule r _ x
  intro a b
  by_cases e : a = b
  · subst b
    have g : (tor a a : G k n) = 0 := Subtype.ext (sub_self _)
    rw [g]; exact Submodule.zero_mem _
  have g : ⁅root (k := k) a b e,root (k := k) b a (Ne.symm e)⁆ = tor a b := by
    apply Subtype.ext
    change (E a b * E b a - E b a * E a b : M k n) = E a a - E b b
    simp [E,Matrix.single_mul_single_same]
  rw [← g]; exact U.lie_mem (r _ _ _)

theorem flat (hn : n ≤ 1) {U : LieIdeal k (G k n)} (proper : U ≠ ⊤) {x : G k n} (hx : x ∈ U) (i j : I n) :
    x.val i i = x.val j j := by
  obtain ⟨d,hd,dg,ev⟩ := isolate hn U hx
  rw [← ev,← ev]
  by_contra ne
  have direct (a b : I n) (h : a ≠ b) (g : d.val a a ≠ d.val b b) : root a b h ∈ U := by
    have m : ⁅root (k := k) a b h,d⁆ ∈ U := U.lie_mem hd
    rw [swap_lie k,diag_root dg] at m
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr g)] using U.smul_mem (d.val a a - d.val b b)⁻¹ m
  apply proper; apply all_roots
  intro a b h
  by_cases e : d.val a a = d.val b b
  · obtain ⟨l,u⟩ : ∃ l : I n, d.val a a ≠ d.val l l := by
      by_cases g : d.val a a = d.val i i
      · exact ⟨j,g ▸ ne⟩
      · exact ⟨i,g⟩
    have v : d.val l l ≠ d.val b b := by rw [← e]; exact Ne.symm u
    have al : a ≠ l := fun g => u (by rw [g])
    have lb : l ≠ b := fun g => v (by rw [g])
    rw [← chain al lb h]; exact U.lie_mem (direct _ _ _ v)
  exact direct a b h e

omit [CharP k 2] in
theorem leftE (a b : I n) (x : M k n) (t : I n) : (E a b * x : M k n) t t = if a = t then x b t else 0 := by
  by_cases e : a = t <;> simp [Matrix.mul_apply,E,Matrix.single_apply,e,ite_mul]

omit [CharP k 2] in
theorem rightE (a b : I n) (x : M k n) (t : I n) : (x * E a b : M k n) t t = if b = t then x t a else 0 := by
  by_cases e : b = t <;> simp [Matrix.mul_apply,E,Matrix.single_apply,e,mul_ite]

theorem scalar_ideal (hn : n ≤ 1) {U : LieIdeal k (G k n)} (proper : U ≠ ⊤) {x : G k n} (hx : x ∈ U) :
    ∃ c : k, x.val = c • (1 : M k n) := by
  refine ⟨x.val 0 0,?_⟩
  ext i j; rw [Matrix.smul_apply,Matrix.one_apply]
  by_cases e : i = j
  · subst j; simpa using flat hn proper hx i 0
  rw [ite_eq_right e,smul_zero]
  obtain ⟨l,u,v⟩ := third i j
  have t := flat hn proper (show ⁅root (k := k) j i (Ne.symm e),x⁆ ∈ U from U.lie_mem hx) i l
  change (E j i * x.val - x.val * E j i : M k n) i i = (E j i * x.val - x.val * E j i : M k n) l l at t
  simpa [leftE,rightE,Ne.symm e,u,v] using t

abbrev Z (k : Type*) [Field k] [CharP k 2] (n : ℕ) := LieAlgebra.center k (G k n)
abbrev Q (k : Type*) [Field k] [CharP k 2] (n : ℕ) := G k n ⧸ Z k n

def π : G k n →ₗ⁅k⁆ Q k n := (Z k n).mkQ

theorem onto (k : Type*) [Field k] [CharP k 2] (n : ℕ) : Function.Surjective (π (k := k) (n := n)) :=
  Submodule.Quotient.mk_surjective (Z k n).toSubmodule

theorem zero_iff {x : G k n} : π x = 0 ↔ x ∈ Z k n := Submodule.Quotient.mk_eq_zero (Z k n).toSubmodule

theorem scalar_central {x : G k n} (c : k) (h : x.val = c • (1 : M k n)) : x ∈ Z k n := by
  apply (LieModule.mem_maxTrivSubmodule k _ _ x).mpr
  intro y; apply Subtype.ext; rw [comm,h,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]; rfl

theorem root_not_central (h : i ≠ j) : (root i j h : G k n) ∉ Z k n := by
  intro e
  obtain ⟨l,u,v⟩ := third i j
  have t := (LieModule.mem_maxTrivSubmodule k (G k n) (G k n) _).mp e (root l i u.symm)
  rw [chain u.symm h v.symm] at t
  have g : (E l j : M k n) l j = 0 := congrArg (fun x : G k n => x.val l j) t
  simp [E] at g

theorem central_scalar (hn : n ≤ 1) {x : G k n} (h : x ∈ Z k n) : ∃ c : k, x.val = c • (1 : M k n) := by
  have p : Z k n ≠ ⊤ := by
    intro e
    apply root_not_central (k := k) (i := idx n 0) (j := idx n 1) (by simp [idx])
    rw [e]; trivial
  exact scalar_ideal hn p h

theorem simple (k : Type*) [Field k] [CharP k 2] (n : ℕ) [hn : Fact (n ≤ 1)] : LieAlgebra.IsSimple k (Q k n) := by
  constructor
  · intro U
    by_cases h : LieIdeal.comap π U = ⊤
    · right; apply top_unique; intro z _
      obtain ⟨x,rfl⟩ := onto k n z
      apply LieIdeal.mem_comap.mp; rw [h]; trivial
    · left; apply bot_unique; intro z hz
      obtain ⟨x,rfl⟩ := onto k n z
      obtain ⟨c,e⟩ := scalar_ideal hn.out h (LieIdeal.mem_comap.mpr hz)
      rw [zero_iff.mpr (scalar_central c e)]; exact Submodule.zero_mem _
  · intro ab
    have ij : idx n 0 ≠ idx n 1 := by simp [idx]
    have jl : idx n 1 ≠ z n := by simp [idx,z]
    have il : idx n 0 ≠ z n := by simp [idx,z]
    apply root_not_central (k := k) il
    rw [← zero_iff,← chain ij jl il,LieHom.map_lie]
    exact ab.trivial _ _

attribute [local instance] simple

def model (k : Type*) [Field k] [CharP k 2] (n : ℕ) [Fact (n ≤ 1)] : Model k where
  V := Q k n

theorem presentation (k : Type*) [Field k] [CharP k 2] (n : ℕ) [Fact (n ≤ 1)] :
    (model k n).ProjectiveSL (n+3) := by
  obtain ⟨f,hf⟩ := (π (k := k) (n := n)).toLinearMap.exists_extend (p := (alg k n).toSubmodule)
  have fix (x : G k n) : f x.val = π x := DFunLike.congr_fun hf x
  refine ⟨f,?_,?_,?_⟩
  · intro z
    obtain ⟨x,h⟩ := onto k n z
    exact ⟨x,x.2,(fix x).trans h⟩
  · intro x hx y hy
    let a : G k n := ⟨x,hx⟩
    let b : G k n := ⟨y,hy⟩
    change f (⁅a,b⁆ : G k n).val = ⁅f a.val,f b.val⁆
    rw [fix,fix,fix,LieHom.map_lie]
  · intro x hx
    let a : G k n := ⟨x,hx⟩
    change f a.val = (0 : Q k n) ↔ ∀ y ∈ alg k n, x*y = y*x
    rw [fix,zero_iff]
    rw [show a ∈ Z k n ↔ ∀ y : G k n, ⁅y,a⁆ = 0 from LieModule.mem_maxTrivSubmodule k _ _ a]
    constructor
    · intro h y hy
      have g := congrArg Subtype.val (h (⟨y,hy⟩ : G k n))
      exact (sub_eq_zero.mp (show y*x-x*y = 0 from g)).symm
    · intro h y
      exact Subtype.ext (sub_eq_zero.mpr (h y y.2).symm)

theorem center3 (k : Type*) [Field k] [CharP k 2] : (Z k 0).toSubmodule = ⊥ := by
  apply bot_unique; intro x hx
  obtain ⟨c,e⟩ := central_scalar (n := 0) (by decide) (show x ∈ Z k 0 from hx)
  have t : x.val.trace = 0 := x.2
  rw [e] at t
  change (∑ i : Fin 3, (c • (1 : M k 0)) i i) = 0 at t
  rw [Fin.sum_univ_three] at t
  simp [twice] at t
  change x = 0
  apply Subtype.ext; rw [e,t,zero_smul]; rfl

def unit (k : Type*) [Field k] [CharP k 2] : G k 1 := by
  refine ⟨1,?_⟩
  change (∑ i : Fin 4, (1 : M k 1) i i) = 0
  rw [Fin.sum_univ_four]; simp [twice]

theorem center_eq (k : Type*) [Field k] [CharP k 2] :
    (Z k 1).toSubmodule = Submodule.span k {unit k} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c,e⟩ := central_scalar (n := 1) (by decide) (show x ∈ Z k 1 from hx)
    exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext e.symm⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    exact scalar_central 1 (by rw [one_smul]; rfl)

theorem dim_Q (k : Type*) [Field k] [CharP k 2] (n : ℕ) (hn : n ≤ 1) :
    finrank k (Q k n) = 8+6*n := by
  have e : finrank k (Q k n) + finrank k (Z k n).toSubmodule = finrank k (G k n) :=
    Submodule.finrank_quotient_add_finrank _
  have a := dim_alg k n
  interval_cases n
  · rw [center3,finrank_bot] at e; omega
  · have nz : unit k ≠ 0 := fun h => one_ne_zero (show (1 : M k 1) = 0 from congrArg Subtype.val h)
    rw [center_eq,finrank_span_singleton nz] at e; omega

end LieCharTwo.PSL
