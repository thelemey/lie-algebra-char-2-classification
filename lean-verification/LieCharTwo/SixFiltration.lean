import LieCharTwo.SixAction

namespace LieCharTwo.SixFiltration

open Module

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- The subspace spanned by all brackets, before passing to the graded quotient. -/
def brackets (U V : Submodule k L) :=
  Submodule.span k {z | ∃ x ∈ U, ∃ y ∈ V, ⁅x,y⁆ = z}

theorem brackets_le {U V W : Submodule k L} :
    brackets U V ≤ W ↔ ∀ x ∈ U, ∀ y ∈ V, ⁅x,y⁆ ∈ W := by
  rw [brackets, Submodule.span_le]
  constructor
  · intro h x hx y hy
    exact h ⟨x,hx,y,hy,rfl⟩
  · rintro h _ ⟨x,hx,y,hy,rfl⟩
    exact h x hx y hy

variable (P : Submodule k L)

def step (U : Submodule k L) : Submodule k L where
  carrier := {x | x ∈ U ∧ ∀ y ∈ P, ⁅x,y⁆ ∈ U}
  zero_mem' := ⟨U.zero_mem, fun y _ => by rw [zero_lie]; exact U.zero_mem⟩
  add_mem' := by
    rintro x z ⟨hx,h⟩ ⟨hz,g⟩
    exact ⟨U.add_mem hx hz, fun y hy => by rw [add_lie]; exact U.add_mem (h y hy) (g y hy)⟩
  smul_mem' := by
    rintro t x ⟨hx,h⟩
    exact ⟨U.smul_mem t hx, fun y hy => by rw [smul_lie]; exact U.smul_mem _ (h y hy)⟩

/-- Index i means degree i - 2, starting with the entire algebra. -/
def stage : ℕ → Submodule k L
  | 0 => ⊤
  | 1 => P
  | n+2 => step P (stage (n+1))

theorem mem_stage {i : ℕ} {x : L} : x ∈ stage P (i+2) ↔
    x ∈ stage P (i+1) ∧ ∀ y ∈ P, ⁅x,y⁆ ∈ stage P (i+1) := by rw [stage]; rfl

theorem descending : Antitone (stage P) := by
  apply antitone_nat_of_succ_le
  rintro (_|n)
  · exact le_top
  · exact fun _ hx => ((mem_stage P).mp hx).1

theorem lower (i : ℕ) {x y : L} (hx : x ∈ stage P i) (hy : y ∈ P) :
    ⁅x,y⁆ ∈ stage P (i-1) := by
  match i with
  | 0 | 1 => exact Submodule.mem_top
  | n+2 => exact ((mem_stage P).mp hx).2 y hy

/-- The degree -2 step uses only the generation of L by P and its brackets. -/
theorem low (gen : P ⊔ brackets P P = ⊤) {x : L} (hx : x ∈ stage P 3) (y : L) :
    ⁅x,y⁆ ∈ P := by
  have act (z : L) (hz : z ∈ P) : ⁅x,z⁆ ∈ stage P 2 := ((mem_stage P).mp hx).2 z hz
  have h : brackets P P ≤ P.comap (LieAlgebra.ad k L x) := by
    apply brackets_le.mpr
    intro a ha b hb
    change ⁅x,⁅a,b⁆⁆ ∈ P
    rw [leibniz_lie, ← lie_skew a ⁅x,b⁆]
    exact P.add_mem (lower P 2 (act a ha) hb) (P.neg_mem (lower P 2 (act b hb) ha))
  have t : P ⊔ brackets P P ≤ P.comap (LieAlgebra.ad k L x) :=
    sup_le (fun z hz => descending P (by decide : 1 ≤ 2) (act z hz)) h
  rw [gen] at t
  exact t (Submodule.mem_top : y ∈ (⊤ : Submodule k L))

theorem filtered (gen : P ⊔ brackets P P = ⊤) {i j r : ℕ} (h : r+2 ≤ i+j)
    {x y : L} (hx : x ∈ stage P i) (hy : y ∈ stage P j) : ⁅x,y⁆ ∈ stage P r := by
  induction r generalizing i j x y with
  | zero => exact Submodule.mem_top
  | succ r ih =>
    cases r with
    | zero =>
      by_cases a : 3 ≤ i
      · exact low P gen (descending P a hx) y
      by_cases b : 3 ≤ j
      · rw [← lie_skew]
        exact P.neg_mem (low P gen (descending P b hy) x)
      by_cases g : i = 2
      · exact lower P 2 (descending P g.ge hx) (descending P (by omega : 1 ≤ j) hy)
      rw [← lie_skew]
      exact P.neg_mem (lower P 2 (descending P (by omega : 2 ≤ j) hy)
        (descending P (by omega : 1 ≤ i) hx))
    | succ r =>
      apply (mem_stage P).mpr
      refine ⟨ih (by omega : r+1+2 ≤ i+j) hx hy, ?_⟩
      intro z hz
      rw [lie_lie]
      exact (stage P (r+1)).sub_mem
        (ih (by omega : r+1+2 ≤ i+(j-1)) hx (lower P j hy hz))
        (ih (by omega : r+1+2 ≤ j+(i-1)) hy (lower P i hx hz))

theorem trapped (U : LieIdeal k L) (h : U.toSubmodule ≤ P) (i : ℕ) :
    U.toSubmodule ≤ stage P (i+1) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro x hx
    apply (mem_stage P).mpr
    refine ⟨ih hx, fun y _ => ih ?_⟩
    rw [← lie_skew]
    exact U.neg_mem (U.lie_mem hx)

variable [FiniteDimensional k L]

/-- The only dimension tests on the initial terms. -/
structure Sizes : Prop where
  total : finrank k L = 59
  plane : finrank k P = 58
  zero : finrank k (stage P 2) = 52
  first : finrank k (stage P 3) = 37
  second : finrank k (stage P 4) = 21
  third : finrank k (stage P 5) = 6
  stop : finrank k (stage P 6) = 0

variable {P}

theorem hyper (d : Sizes P) {W : Submodule k L} (h : ¬ W ≤ P) : W ⊔ P = ⊤ := by
  have t : P < W ⊔ P := lt_of_le_not_ge le_sup_right fun g => h (le_sup_left.trans g)
  have u := Submodule.finrank_lt_finrank_of_lt t
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top, d.total]
  rw [d.plane] at u
  omega

theorem generates (d : Sizes P) : P ⊔ brackets P P = ⊤ := by
  rw [sup_comm]
  apply hyper d
  intro h
  have g : P ≤ stage P 2 := fun x hx => (mem_stage P).mpr ⟨hx,brackets_le.mp h x hx⟩
  have t := Submodule.finrank_mono g
  rw [d.zero, d.plane] at t
  omega

/-- Rank of the image of the bracket modulo the next filtration step. -/
noncomputable def imageRank (P : Submodule k L) (i j r : ℕ) :=
  finrank k (brackets (stage P i) (stage P j) ⊔ stage P (r+1) : Submodule k L) -
    finrank k (stage P (r+1))

structure Ranks (P : Submodule k L) : Prop where
  low : imageRank P 0 3 1 = 6
  zero : imageRank P 1 3 2 = 15
  first : imageRank P 1 4 3 = 16
  second : imageRank P 1 5 4 = 15
  third : imageRank P 3 4 5 = 6

theorem covers (d : Sizes P) {i j r : ℕ} (h : r+2 ≤ i+j)
    (rk : imageRank P i j r + finrank k (stage P (r+1)) = finrank k (stage P r)) :
    stage P r ≤ brackets (stage P i) (stage P j) ⊔ stage P (r+1) := by
  have t : brackets (stage P i) (stage P j) ⊔ stage P (r+1) ≤ stage P r :=
    sup_le (brackets_le.mpr fun _ hx _ hy => filtered P (generates d) h hx hy)
      (descending P (Nat.le_succ r))
  apply (Submodule.eq_of_le_of_finrank_le t ?_).ge
  have u := Submodule.finrank_mono (show stage P (r+1) ≤
      brackets (stage P i) (stage P j) ⊔ stage P (r+1) from le_sup_right)
  unfold imageRank at rk
  omega

/-- Lift a bracket calculation to an arbitrary subspace stable under the right factors. -/
theorem advance (d : Sizes P) {i j r : ℕ} (h : r+2 ≤ i+j)
    (rk : imageRank P i j r + finrank k (stage P (r+1)) = finrank k (stage P r))
    {W : Submodule k L} (hit : stage P i ≤ W ⊔ stage P (i+1))
    (stable : ∀ x ∈ W, ∀ y ∈ stage P j, ⁅x,y⁆ ∈ W) :
    stage P r ≤ W ⊔ stage P (r+1) := by
  apply (covers d h rk).trans
  refine sup_le (brackets_le.mpr ?_) le_sup_right
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hit hx)
  rw [add_lie]
  exact Submodule.mem_sup.mpr ⟨_, stable a ha y hy, _,
    filtered P (generates d) (by omega : r+1+2 ≤ i+1+j) hb hy, rfl⟩

omit [FiniteDimensional k L] in
theorem join_step {A B W : Submodule k L} (hit : A ≤ W ⊔ B) (sub : B ≤ W) : A ≤ W :=
  hit.trans (sup_le le_rfl sub)

theorem simple (d : Sizes P) (r : Ranks P) : LieAlgebra.IsSimple k L := by
  constructor
  · intro U
    by_cases h : U.toSubmodule ≤ P
    · left
      have t := trapped P U h 5
      rw [Submodule.finrank_eq_zero.mp d.stop] at t
      exact bot_unique t
    right
    let W := U.toSubmodule
    have g (i : ℕ) : ∀ x ∈ W, ∀ y ∈ stage P i, ⁅x,y⁆ ∈ W := by
      intro x hx y _
      rw [← lie_skew]
      exact U.neg_mem (U.lie_mem hx)
    have h0 : stage P 0 ≤ W ⊔ stage P 1 := (hyper d h).ge
    have h1 := advance d (r := 1) (by decide : 1+2 ≤ 0+3)
      (by rw [r.low, d.zero, show stage P 1 = P from rfl, d.plane]) h0 (g 3)
    have h2 := advance d (r := 2) (by decide : 2+2 ≤ 1+3)
      (by rw [r.zero, d.first, d.zero]) h1 (g 3)
    have h3 := advance d (r := 3) (by decide : 3+2 ≤ 1+4)
      (by rw [r.first, d.second, d.first]) h1 (g 4)
    have h4 := advance d (r := 4) (by decide : 4+2 ≤ 1+5)
      (by rw [r.second, d.third, d.second]) h1 (g 5)
    have h5 := advance d (r := 5) (by decide : 5+2 ≤ 3+4)
      (by rw [r.third, d.stop, d.third]) h3 (g 4)
    have z : stage P 6 ≤ W := (Submodule.finrank_eq_zero.mp d.stop).le.trans bot_le
    have top := join_step h0 (join_step h1 (join_step h2
      (join_step h3 (join_step h4 (join_step h5 z)))))
    exact top_unique top
  · intro ab
    have b : brackets P P ≤ P := brackets_le.mpr fun x _ y _ => by rw [ab.trivial]; exact P.zero_mem
    have e := generates d
    rw [sup_eq_left.mpr b] at e
    have t := d.plane
    rw [e, finrank_top, d.total] at t
    omega

/-- This is F₀ in the indexing of note 257. -/
def base (d : Sizes P) : LieSubalgebra k L where
  toSubmodule := stage P 2
  lie_mem' := fun hx hy => filtered P (generates d) (by decide : 2+2 ≤ 2+2) hx hy

theorem codim (d : Sizes P) : finrank k (L ⧸ (base d).toSubmodule) = 7 := by
  have t := (stage P 2).finrank_quotient_add_finrank
  rw [d.zero, d.total] at t
  change finrank k (L ⧸ stage P 2) = 7
  omega

theorem intermediate (d : Sizes P) (U : LieSubalgebra k L) (hp : P ≤ U.toSubmodule) : U = ⊤ := by
  have b : brackets P P ≤ U.toSubmodule :=
    brackets_le.mpr fun _ hx _ hy => U.lie_mem (hp hx) (hp hy)
  have t := sup_le hp b
  rw [generates d] at t
  exact top_unique t

theorem outside (d : Sizes P) (rank : imageRank P 0 3 1 = 6)
    (U : LieSubalgebra k L) (hu : base d ≤ U) (out : ¬ U.toSubmodule ≤ P) : U = ⊤ := by
  have sub : stage P 2 ≤ U.toSubmodule := hu
  have h0 : stage P 0 ≤ U.toSubmodule ⊔ stage P 1 := (hyper d out).ge
  have t := advance d (r := 1) (by decide : 1+2 ≤ 0+3)
    (by rw [rank, d.zero, show stage P 1 = P from rfl, d.plane]) h0
    (fun _ hx _ hy => U.lie_mem hx (sub (descending P (by decide : 2 ≤ 3) hy)))
  exact intermediate d U (join_step t sub)

/-- Only four actions modulo F₀ are needed for maximality. -/
structure Action (P : Submodule k L) where
  q : L →ₗ[k] SixAction.V k
  vanish : ∀ x ∈ P, q x = 0 ↔ x ∈ stage P 2
  lift : Fin 4 → L
  mem : ∀ a, lift a ∈ stage P 2
  act : ∀ a, ∀ x ∈ P, q ⁅lift a,x⁆ = SixAction.op k (SixAction.pick a) (q x)

theorem inside (d : Sizes P) (A : Action P) (U : LieSubalgebra k L)
    (hu : base d < U) (hp : U.toSubmodule ≤ P) : U = ⊤ := by
  have sub : stage P 2 ≤ U.toSubmodule := hu.le
  have stable : ∀ a, ∀ x ∈ U.toSubmodule.map A.q,
      SixAction.op k (SixAction.pick a) x ∈ U.toSubmodule.map A.q := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_, U.lie_mem (sub (A.mem a)) hx, A.act a x (hp hx)⟩
  rcases SixAction.irreducible _ stable with z | t
  · exfalso
    apply hu.not_ge
    intro x hx
    apply (A.vanish x (hp hx)).mp
    have g : A.q x ∈ U.toSubmodule.map A.q := ⟨x,hx,rfl⟩
    rw [z] at g
    exact g
  · apply intermediate d
    intro x hx
    obtain ⟨y,hy,e⟩ := (show A.q x ∈ U.toSubmodule.map A.q by rw [t]; exact Submodule.mem_top)
    have s := sub ((A.vanish (x-y) (P.sub_mem hx (hp hy))).mp (by rw [map_sub, e, sub_self]))
    exact (sub_add_cancel x y) ▸ U.add_mem s hy

theorem maximal (d : Sizes P) (rank : imageRank P 0 3 1 = 6) (A : Action P) :
    IsCoatom (base d) := by
  constructor
  · intro h
    have e : stage P 2 = ⊤ := congrArg LieSubalgebra.toSubmodule h
    have t := d.zero
    rw [e, finrank_top, d.total] at t
    omega
  · intro U hu
    by_cases hp : U.toSubmodule ≤ P
    · exact inside d A U hu hp
    · exact outside d rank U hu.le hp

abbrev Layer (P : Submodule k L) (i : ℕ) :=
  (stage P i) ⧸ (stage P (i+1)).comap (stage P i).subtype

theorem dim_layer (P : Submodule k L) (i : ℕ) :
    finrank k (Layer P i) + finrank k (stage P (i+1)) = finrank k (stage P i) := by
  have h := ((stage P (i+1)).comap (stage P i).subtype).finrank_quotient_add_finrank
  rw [← Submodule.finrank_map_subtype_eq (stage P i), Submodule.map_comap_subtype,
    inf_eq_right.mpr (descending P (Nat.le_succ i))] at h
  exact h

theorem dimensions (d : Sizes P) (i : Fin 6) :
    finrank k (Layer P i.val) = (![1,6,15,16,15,6] : Fin 6 → ℕ) i := by
  have g : finrank k (stage P 0) = 59 := by rw [stage, finrank_top, d.total]
  have t : finrank k (stage P 1) = 58 := d.plane
  have a := dim_layer P i.val
  fin_cases i <;> norm_num [g, t, d.zero, d.first, d.second, d.third, d.stop] at a ⊢ <;> omega

/-- The normalizer of the hyperplane in the ambient Lie algebra. -/
def stabilizer (P : Submodule k L) : LieSubalgebra k L where
  carrier := {x | ∀ y ∈ P, ⁅x,y⁆ ∈ P}
  zero_mem' := fun y _ => by rw [zero_lie]; exact P.zero_mem
  add_mem' := fun {x z} hx hz y hy => by rw [add_lie]; exact P.add_mem (hx y hy) (hz y hy)
  smul_mem' := fun t x hx y hy => by rw [smul_lie]; exact P.smul_mem t (hx y hy)
  lie_mem' := fun {x z} hx hz y hy => by
    rw [lie_lie]
    exact P.sub_mem (hx _ (hz y hy)) (hz _ (hx y hy))

theorem normalize_plane (d : Sizes P) (rank : imageRank P 0 3 1 = 6) :
    stabilizer P = base d := by
  have le : base d ≤ stabilizer P := fun _ hx => ((mem_stage P).mp hx).2
  apply le_antisymm _ le
  by_cases h : (stabilizer P).toSubmodule ≤ P
  · exact fun _ hx => (mem_stage P).mpr ⟨h hx,hx⟩
  have all := outside d rank _ le h
  have b : brackets P P ≤ P := by
    apply brackets_le.mpr
    intro x _ y hy
    have g : x ∈ stabilizer P := by rw [all]; trivial
    exact g y hy
  have e := generates d
  rw [sup_eq_left.mpr b] at e
  have t := d.plane
  rw [e, finrank_top, d.total] at t
  omega

/-- Recover the same normalizer from D once P = D + [L,D] and [F₀,F₀] = D. -/
theorem normalize_derived (d : Sizes P) (rank : imageRank P 0 3 1 = 6)
    (D : LieSubalgebra k L)
    (hp : P = D.toSubmodule ⊔ brackets ⊤ D.toSubmodule)
    (hd : brackets (stage P 2) (stage P 2) = D.toSubmodule) : D.normalizer = base d := by
  apply le_antisymm
  · rw [← normalize_plane d rank]
    intro x hx
    have g := (D.mem_normalizer_iff x).mp hx
    have a : D.toSubmodule ≤ P := by rw [hp]; exact le_sup_left
    have b : brackets ⊤ D.toSubmodule ≤ P := by rw [hp]; exact le_sup_right
    have t : P ≤ P.comap (LieAlgebra.ad k L x) := by
      conv_lhs => rw [hp]
      refine sup_le (fun y hy => a (g y hy)) (brackets_le.mpr ?_)
      intro y _ z hz
      change ⁅x,⁅y,z⁆⁆ ∈ P
      rw [leibniz_lie]
      exact P.add_mem (brackets_le.mp b _ Submodule.mem_top _ hz)
        (brackets_le.mp b _ Submodule.mem_top _ (g _ hz))
    exact fun _ hy => t hy
  · have a : D.toSubmodule ≤ stage P 2 := by
      rw [← hd]
      exact brackets_le.mpr fun _ hx _ hy => (base d).lie_mem hx hy
    intro x hx
    apply (D.mem_normalizer_iff x).mpr
    exact fun y hy => brackets_le.mp hd.le x hx y (a hy)

end LieCharTwo.SixFiltration
