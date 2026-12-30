import LieCharTwo.ToralRank

namespace LieCharTwo.GeneralRank

open Module LinearMap Filter Polynomial

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
local notation "D" => LieDerivation k L L

/-- Polynomial curves in the ambient derivation space. -/
inductive Curve : (k → D) → Prop where
  | const (x : D) : Curve (fun _ => x)
  | add {f g} : Curve f → Curve g → Curve (fun t => f t + g t)
  | scale (p : k[X]) {f} : Curve f → Curve (fun t => p.eval t • f t)

omit [CharP k 2] in
theorem bracket {f g : k → D} (h : Curve f) (j : Curve g) : Curve (fun t => ⁅f t,g t⁆) := by
  induction h with
  | const x =>
    induction j with
    | const y => exact Curve.const _
    | add _ _ u v => simp only [lie_add]; exact u.add v
    | scale p _ u => simp only [lie_smul (R := k)]; exact Curve.scale p u
  | add _ _ u v => simp only [add_lie]; exact u.add v
  | scale p _ u => simp only [smul_lie (R := k)]; exact Curve.scale p u

theorem squared {f : k → D} (h : Curve f) : Curve (fun t => square (f t)) := by
  induction h with
  | const x => exact Curve.const _
  | add a b u v => simp only [Frame.sq_add]; exact (u.add v).add (bracket a b)
  | scale p _ u => simpa only [Frame.sq_smul, eval_mul] using Curve.scale (p*p) u

omit [CharP k 2] in
theorem polynomial {f : k → D} (h : Curve f) (p : D →ₗ[k] Fin n → k) (j : Fin n) :
    ∃ B : k[X], ∀ t, B.eval t = p (f t) j := by
  induction h with
  | const x => exact ⟨C (p x j), fun _ => eval_C⟩
  | add _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨a+b, fun t => by simp [ha,hb]⟩
  | scale q _ u =>
    obtain ⟨a,ha⟩ := u
    exact ⟨q*a, fun t => by simp [ha]⟩

def power (A : D) : ℕ → D
  | 0 => A
  | i+1 => square (power A i)

theorem power_curve (A B : D) (i : ℕ) : Curve (fun t : k => power (A + t • B) i) := by
  induction i with
  | zero => simpa only [power, eval_X] using (Curve.const A).add (Curve.scale X (Curve.const B))
  | succ i ih => exact squared ih

theorem powers_mem {A : D} (ha : A ∈ envelope k L) (i : ℕ) : power A i ∈ envelope k L := by
  induction i with
  | zero => exact ha
  | succ i ih => exact square_mem ih

theorem commute (A B : D) (h : ⁅A,B⁆ = 0) (i : ℕ) : ⁅power A i,B⁆ = 0 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [power, square_bracket, ih, lie_zero]

def minor (A : D) (p : D →ₗ[k] Fin n → k) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i => p (power A i.val)

theorem line (A B : D) (p : D →ₗ[k] Fin n → k) (init : (minor A p).det ≠ 0) :
    ∀ᶠ t : k in cofinite, LinearIndependent k (fun i : Fin n => power (A + t • B) i.val) := by
  choose a ha using fun i : Fin n => fun j => polynomial (power_curve A B i.val) p j
  let M := Matrix.of a
  have ev (t : k) : Polynomial.eval t M.det = (minor (A + t • B) p).det := by
    change Polynomial.evalRingHom t M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact ha i j t
  have ne : M.det ≠ 0 := by
    intro eq
    have g := ev 0
    rw [eq, eval_zero, zero_smul, add_zero] at g
    exact init g.symm
  apply eventually_cofinite.mpr
  apply (Polynomial.finite_setOfPred_isRoot ne).subset
  intro t bad
  change Polynomial.eval t M.det = 0
  rw [ev]
  by_contra fail
  apply bad
  apply LinearIndependent.of_comp p
  exact Matrix.linearIndependent_rows_of_det_ne_zero fail

/-- Choose arbitrarily many distinct successive Frobenius powers. -/
theorem distinct (K : Type*) [Field K] [Infinite K] (m : ℕ) :
    ∃ c : K, Function.Injective (fun i : Fin m => c^(2^i.val : ℕ)) := by
  have h : ∀ᶠ c : K in cofinite, ∀ i j : Fin m, c^(2^i.val : ℕ) = c^(2^j.val : ℕ) → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ _ => eq
    have nz : (X : K[X])^(2^i.val : ℕ) - X^(2^j.val : ℕ) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have t := congrArg natDegree e
      rw [natDegree_X_pow,natDegree_X_pow] at t
      exact eq (Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective t))
    apply eventually_cofinite.mpr
    apply (Polynomial.finite_setOfPred_isRoot nz).subset
    intro c bad
    change Polynomial.eval c _ = 0
    by_contra fail
    apply bad
    intro e
    exact False.elim (fail (by simp [e]))
  obtain ⟨c,hc⟩ := h.exists
  exact ⟨c,fun i j => hc i j⟩

/-- The first n restricted powers of one element span the given torus. -/
theorem cyclic [Infinite k] (S : Frame k L n) :
    ∃ A ∈ envelope k L, ∃ p : D →ₗ[k] Fin n → k, (minor A p).det ≠ 0 ∧
      ∀ i : Fin n, power A i.val ∈ Submodule.span k (Set.range S.op) := by
  obtain ⟨c,hc⟩ := distinct k n
  let T (t : k) := ∑ j : Fin n, t^j.val • S.op j
  have comm (i j) : ⁅S.op i,S.op j⁆ = 0 := by
    ext v
    rw [LieDerivation.lie_apply,S.commute i j,sub_self]
    rfl
  have id (i) : square (S.op i) = S.op i := by ext v; exact S.idem i v
  have step (t : k) : square (T t) = T (t^2) := by
    unfold T
    rw [Frame.sq_sum _ comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [id,← pow_two,← pow_mul,← pow_mul,Nat.mul_comm]
  have repr (i : ℕ) : power (T c) i = T (c^(2^i : ℕ)) := by
    induction i with
    | zero => simp [power]
    | succ i ih => rw [power,ih,step,← pow_mul,pow_succ]
  obtain ⟨p,hp,_⟩ := S.coordinates
  have mat : minor (T c) p = Matrix.vandermonde (fun i : Fin n => c^(2^i.val : ℕ)) := by
    ext i j
    rw [Matrix.vandermonde_apply]
    change p (power (T c) i.val) j = _
    rw [repr]
    simp [T,Finset.sum_apply,hp]
  refine ⟨T c,(envelope k L).toSubmodule.sum_mem fun j _ =>
    (envelope k L).smul_mem _ (S.inside j),p,?_,?_⟩
  · rw [mat]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hc
  · intro i
    rw [repr]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

/-- The centralizer of the cyclic element is separated by n linear coordinates. -/
theorem regular [Infinite k] {T : Frame k L n} (h : T.SelfCentralizing) :
    ∃ B ∈ envelope k L, ∃ q : D →ₗ[k] Fin n → k,
      ∀ X ∈ envelope k L, ⁅B,X⁆ = 0 → q X = 0 → X = 0 := by
  obtain ⟨B,hB,p,init,mem⟩ := cyclic T
  let Y (i : Fin n) := power B i.val
  have li : LinearIndependent k Y := by
    apply LinearIndependent.of_comp p
    exact Matrix.linearIndependent_rows_of_det_ne_zero init
  have := FiniteDimensional.span_of_finite k (Set.finite_range T.op)
  have eq : Submodule.span k (Set.range Y) = Submodule.span k (Set.range T.op) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact mem i))
    rw [finrank_span_eq_card li, finrank_span_eq_card T.independent]
  obtain ⟨q,_,ker⟩ := T.coordinates
  refine ⟨B,hB,q,?_⟩
  intro X hX co hz
  apply ker X (h X ⟨hX,?_⟩) hz
  intro i
  have z : Submodule.span k (Set.range Y) ≤ LinearMap.ker (LieAlgebra.ad k _ X) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⁅X,power B j.val⁆ = 0
    rw [← lie_skew,commute B X co,neg_zero]
  rw [eq] at z
  have g : ⁅X,T.op i⁆ = 0 := z (Submodule.subset_span ⟨i,rfl⟩)
  rw [← lie_skew,g,neg_zero]

/-- An upper bound from any one centralizer in the restricted envelope. -/
theorem upper [Infinite k] [FiniteDimensional k L] (B : D) (hB : B ∈ envelope k L)
    (q : D →ₗ[k] Fin n → k) (reg : ∀ X ∈ envelope k L, ⁅B,X⁆ = 0 → q X = 0 → X = 0)
    {m : ℕ} (S : Frame k L m) : m ≤ n := by
  obtain ⟨A,hA,p,init,_⟩ := cyclic S
  let E := (envelope k L).toSubmodule
  let F (C : D) := (LieAlgebra.ad k _ C).comp E.subtype
  let f := (F B).prod (q.comp E.subtype)
  let g := (F A).prod (0 : E →ₗ[k] Fin n → k)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact Subtype.ext (reg x x.2 (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  obtain ⟨t,mono,li⟩ := ((Frame.pencil f g inj).and (line A B p init)).exists
  let Z := A + t • B
  have hZ : Z ∈ envelope k L := (envelope k L).add_mem hA ((envelope k L).smul_mem _ hB)
  let Y : Fin m → D := fun i => power Z i.val
  have comm (i) : ⁅Z,Y i⁆ = 0 := by
    rw [← lie_skew]
    exact neg_eq_zero.mpr (commute Z Z (lie_self _) i.val)
  have mem (i) : Y i ∈ E := powers_mem hZ i.val
  have small : LinearIndependent k (q ∘ Y) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    let z := ∑ i, c i • Y i
    have hz : z ∈ E := E.sum_mem fun i _ => E.smul_mem _ (mem i)
    have cz : ⁅Z,z⁆ = 0 := by simp [z,lie_sum,lie_smul (R := k),comm]
    have qz : q z = 0 := by simpa [z,Function.comp_def] using eq
    have zero : (g + t • f) ⟨z,hz⟩ = 0 := by
      apply Prod.ext
      · change ⁅A,z⁆ + t • ⁅B,z⁆ = 0
        simpa only [Z,add_lie,smul_lie (R := k)] using cz
      · change (0 : Fin n → k) + t • q z = 0
        rw [qz,smul_zero,add_zero]
    have zv : z = 0 := congrArg Subtype.val (mono (zero.trans (map_zero _).symm))
    exact Fintype.linearIndependent_iff.mp (show LinearIndependent k Y from li) c zv
  simpa using small.fintype_card_le_finrank

/-- A self-centralizing torus has maximum possible dimension, in all ranks. -/
theorem maximal [Infinite k] [FiniteDimensional k L] {T : Frame k L n}
    (h : T.SelfCentralizing) : HasRank k L n := by
  obtain ⟨B,hB,q,g⟩ := regular h
  exact ⟨⟨T⟩,fun _ ⟨S⟩ => upper B hB q g S⟩

/-- The centralizer is taken inside the restricted envelope, not in all derivations. -/
def centralizer (B : D) : Submodule k D :=
  (envelope k L).toSubmodule ⊓ LinearMap.ker (LieAlgebra.ad k _ B)

theorem le_centralizer [Infinite k] [FiniteDimensional k L] (B : D) (hB : B ∈ envelope k L)
    (S : Frame k L n) : n ≤ finrank k (centralizer B) := by
  let e := (Module.finBasis k (centralizer B)).equivFun
  obtain ⟨p,hp⟩ := e.toLinearMap.exists_extend
  apply upper B hB p _ S
  intro X hx co hz
  let v : centralizer B := ⟨X,hx,co⟩
  have t : e v = 0 := by
    change e.toLinearMap v = 0
    rw [← hp]
    exact hz
  exact congrArg Subtype.val (e.injective (t.trans (map_zero e).symm))

/-- A sharp numerical centralizer bound suffices to certify a proposed frame. -/
theorem of_finrank_le [Infinite k] [FiniteDimensional k L] (S : Frame k L n)
    (B : D) (hB : B ∈ envelope k L) (bound : finrank k (centralizer B) ≤ n) :
    HasRank k L n :=
  ⟨⟨S⟩,fun _ ⟨T⟩ => (le_centralizer B hB T).trans bound⟩

end LieCharTwo.GeneralRank
