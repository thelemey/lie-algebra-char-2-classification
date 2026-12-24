import LieCharTwo.Restricted

namespace LieCharTwo.Frame
open Module LinearMap Filter Polynomial
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {n : ℕ} {S : Frame k L n} {T : Frame k L 2}

/-- Extend coordinates on the toral span to the ambient derivations. -/
theorem coordinates (S : Frame k L n) :
    ∃ p : LieDerivation k L L →ₗ[k] Fin n → k,
      (∀ i j, p (S.op i) j = if i = j then 1 else 0) ∧
      ∀ D ∈ Submodule.span k (Set.range S.op), p D = 0 → D = 0 := by
  obtain ⟨p,hp⟩ := (Finsupp.lcoeFun.comp S.independent.repr).exists_extend
  refine ⟨p,?_,?_⟩
  · intro i j
    let v : Submodule.span k (Set.range S.op) := ⟨S.op i,Submodule.subset_span ⟨i,rfl⟩⟩
    change ((p.comp (Submodule.subtype _)) v) j = _
    rw [hp,comp_apply,S.independent.repr_eq_single i v rfl]
    change Finsupp.single i (1 : k) j = _; simp [Finsupp.single_apply,eq_comm]
  · intro D hD g
    let v : Submodule.span k (Set.range S.op) := ⟨D,hD⟩
    change p.comp (Submodule.subtype _) v = 0 at g
    rw [hp,comp_apply] at g
    have e : S.independent.repr v = 0 := DFunLike.ext _ _ (congrFun g)
    have s := S.independent.linearCombination_repr v
    rw [e,map_zero] at s; exact s.symm

variable [FiniteDimensional k L] [IsAlgClosed k]

omit [CharP k 2] [IsAlgClosed k] in
/-- Injectivity of a linear pencil holds off finitely many scalars when its
leading coefficient is injective. -/
theorem pencil {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] (f g : V →ₗ[k] W) (hf : Function.Injective f) :
    ∀ᶠ t : k in cofinite, Function.Injective (g + t • f) := by
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  apply eventually_cofinite.mpr
  apply (End.finite_hasEigenvalue (-(p.comp g))).subset
  intro t bad
  change ¬Function.Injective _ at bad
  rw [injective_iff_map_eq_zero (g + t • f)] at bad
  push Not at bad
  obtain ⟨x,hx,nx⟩ := bad
  have e := congrArg p hx
  change p (g x + t • f x) = p 0 at e
  have fix : p (f x) = x := DFunLike.congr_fun hp x
  rw [map_zero,map_add,map_smul,fix] at e
  apply End.hasEigenvalue_iff.mpr
  intro eq
  apply nx
  apply (Submodule.eq_bot_iff _).mp eq x
  apply End.mem_eigenspace_iff.mpr
  change -p (g x) = t • x
  exact neg_eq_of_add_eq_zero_right e

theorem fourth_ne (k : Type*) [Field k] [IsAlgClosed k] : ∃ c : k, c^4 ≠ c := by
  by_contra! h
  have eq : (Polynomial.X : k[X])^4 = Polynomial.X := Polynomial.funext fun r => by simpa using h r
  have g := congrArg (fun p : k[X] => p.coeff 4) eq
  simp [Polynomial.coeff_X] at g

omit [FiniteDimensional k L] in
/-- A three-dimensional torus supplies a derivation whose first three
restricted powers can be separated by linear coordinates. -/
theorem three_powers (S : Frame k L 3) :
    ∃ A ∈ envelope k L, ∃ p : LieDerivation k L L →ₗ[k] Fin 3 → k,
      (Matrix.of ![p A,p (square A),p (square (square A))]).det ≠ 0 := by
  obtain ⟨c,nc⟩ := fourth_ne k
  have n : c^2 ≠ c := fun e => nc (by rw [show c^4 = (c^2)^2 by ring,e,e])
  have m : c^4 ≠ c^2 := fun e => n (frobenius_inj k 2 (show (c^2)^2 = c^2 by rw [show (c^2)^2 = c^4 by ring,e]))
  let r : Fin 3 → k := ![c,c^2,c^4]
  have inj : Function.Injective r := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,n,n.symm,m,m.symm,nc,nc.symm]
  obtain ⟨p,hp,_⟩ := S.coordinates
  let A (t : k) := S.op 0 + t • S.op 1 + t^2 • S.op 2
  have co (i j) : ⁅S.op i,S.op j⁆ = 0 := by ext v; rw [LieDerivation.lie_apply,S.commute i j,sub_self]; rfl
  have id (i) : square (S.op i) = S.op i := by ext v; exact S.idem i v
  have sq (t) : square (A t) = A (t^2) := by
    simp only [A,sq_add,sq_smul,id,add_lie,lie_smul (R := k),smul_lie (R := k),co,smul_zero,add_zero,← pow_two]
  have ev (t : k) (j : Fin 3) : p (A t) j = t^j.val := by
    fin_cases j <;> simp [A,hp,pow_two]
  refine ⟨A c,(envelope k L).add_mem ((envelope k L).add_mem (S.inside _) ((envelope k L).smul_mem _ (S.inside _)))
    ((envelope k L).smul_mem _ (S.inside _)),p,?_⟩
  rw [sq,sq,show (c^2)^2 = c^4 by ring]
  have mat : Matrix.of ![p (A c),p (A (c^2)),p (A (c^4))] = Matrix.vandermonde r := by
    ext i j; rw [Matrix.vandermonde_apply]; fin_cases i <;> exact ev _ j
  rw [mat]; exact Matrix.det_vandermonde_ne_zero_iff.mpr inj

omit [FiniteDimensional k L] [IsAlgClosed k] in
/-- Along a line of derivations the first three powers remain independent
outside a finite exceptional set, provided a minor is nonzero at zero. -/
theorem powers_line (A B : LieDerivation k L L) (p : LieDerivation k L L →ₗ[k] Fin 3 → k)
    (init : (Matrix.of ![p A,p (square A),p (square (square A))]).det ≠ 0) :
    ∀ᶠ t : k in cofinite, let D := A + t • B; LinearIndependent k ![D,square D,square (square D)] := by
  let D (t : k) := A + t • B
  let M (t : k) := Matrix.of ![p (D t),p (square (D t)),p (square (square (D t)))]
  let C (x : LieDerivation k L L) (j : Fin 3) := Polynomial.C (p x j)
  let X := (Polynomial.X : k[X])
  let a := square A
  let b := square B
  let c := ⁅A,B⁆
  let F : Matrix (Fin 3) (Fin 3) k[X] := Matrix.of ![
    fun j => C A j + X * C B j,
    fun j => C a j + (X*X) * C b j + X * C c j,
    fun j => C (square a) j + ((X*X)*(X*X)) * C (square b) j + (X*X) * C ⁅a,b⁆ j +
      (X*X) * C (square c) j + X * (C ⁅a,c⁆ j + (X*X) * C ⁅b,c⁆ j)]
  have ev (t : k) : Polynomial.eval t F.det = (M t).det := by
    change Polynomial.evalRingHom t F.det = _
    rw [RingHom.map_det]; congr 1
    ext i j
    change Polynomial.eval t (F i j) = _
    fin_cases i <;> simp [F,C,X,M,D,a,b,c,sq_add,sq_smul,add_lie,lie_smul (R := k),smul_lie (R := k),mul_add] <;> exact mul_comm _ _
  have ne : F.det ≠ 0 := by
    intro eq
    have g := ev 0
    rw [eq,Polynomial.eval_zero] at g
    apply init; simpa [M,D] using g.symm
  apply eventually_cofinite.mpr
  apply (Polynomial.finite_setOfPred_isRoot ne).subset
  intro t bad
  change Polynomial.eval t F.det = 0
  rw [ev]; by_contra fail
  apply bad
  apply LinearIndependent.of_comp p
  have eq : p ∘ ![D t,square (D t),square (square (D t))] = (M t).row := by
    funext i; fin_cases i <;> rfl
  rw [eq]; exact Matrix.linearIndependent_rows_of_det_ne_zero fail

omit [FiniteDimensional k L] in
/-- One element suffices to detect the centralizer of this two-torus. -/
theorem SelfCentralizing.regular (h : T.SelfCentralizing) :
    ∃ B ∈ envelope k L, ∃ p : LieDerivation k L L →ₗ[k] Fin 2 → k,
      ∀ D ∈ envelope k L, ⁅B,D⁆ = 0 → p D = 0 → D = 0 := by
  obtain ⟨c,nc⟩ := fourth_ne k
  obtain ⟨p,_,ker⟩ := T.coordinates
  let B := T.op 0 + c • T.op 1
  refine ⟨B,(envelope k L).add_mem (T.inside _) ((envelope k L).smul_mem _ (T.inside _)),p,?_⟩
  intro D hD e g
  apply ker D (h D ⟨hD,?_⟩) g
  have co : ⁅T.op 0,T.op 1⁆ = 0 := by ext v; rw [LieDerivation.lie_apply,T.commute,sub_self]; rfl
  have id (i) : square (T.op i) = T.op i := by ext v; exact T.idem i v
  have s : ⁅square B,D⁆ = 0 := by rw [square_bracket,e,lie_zero]
  unfold B at e s
  rw [sq_add,id,sq_smul,id,lie_smul (R := k),co,smul_zero,add_zero,add_lie,smul_lie (R := k)] at s
  rw [add_lie,smul_lie (R := k)] at e
  have diff := congrArg₂ (· - ·) s e
  rw [add_sub_add_left_eq_sub,← sub_smul,sub_zero] at diff
  have nz : c*c-c ≠ 0 := sub_ne_zero.mpr fun eq => nc (by rw [show c^4 = c*c*(c*c) by ring,eq,eq])
  have z := (smul_eq_zero.mp diff).resolve_left nz
  rw [z,smul_zero,add_zero] at e
  intro i; fin_cases i; exact e; exact z

/-- A self-centralizing two-torus in the minimal envelope has maximum
dimension. This needs no simplicity assumption. -/
theorem SelfCentralizing.hasRank (h : T.SelfCentralizing) : HasRank k L 2 := by
  refine ⟨⟨T⟩,?_⟩
  rintro m ⟨S⟩
  by_contra no
  let j : Fin 3 → Fin m := Fin.castLE (by omega : 3 ≤ m)
  let U : Frame k L 3 := {
    op := S.op ∘ j
    inside i := S.inside _
    independent := S.independent.comp j (fun _ _ g => Fin.ext (congrArg (fun i : Fin m => i.val) g))
    commute i l := S.commute _ _
    idem i := S.idem _ }
  obtain ⟨A,hA,p,init⟩ := three_powers U
  obtain ⟨B,hB,q,reg⟩ := h.regular
  let E := (envelope k L).toSubmodule
  let F (C : LieDerivation k L L) := (LieAlgebra.ad k _ C).comp E.subtype
  let f := (F B).prod (q.comp E.subtype)
  let g := (F A).prod (0 : E →ₗ[k] Fin 2 → k)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact Subtype.ext (reg x x.2 (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  obtain ⟨t,mono,li⟩ := ((pencil f g inj).and (powers_line A B p init)).exists
  let D := A + t • B
  have hD : D ∈ envelope k L := (envelope k L).add_mem hA ((envelope k L).smul_mem _ hB)
  let Y : Fin 3 → LieDerivation k L L := ![D,square D,square (square D)]
  have comm (i) : ⁅D,Y i⁆ = 0 := by
    rw [swap_lie k]
    fin_cases i <;> simp [Y,square_bracket]
  have mem (i) : Y i ∈ E := by
    fin_cases i; exact hD; exact square_mem hD; exact square_mem (square_mem hD)
  have small : LinearIndependent k (q ∘ Y) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    let z := ∑ i, c i • Y i
    have hz : z ∈ E := E.sum_mem fun i _ => E.smul_mem _ (mem i)
    have cz : ⁅D,z⁆ = 0 := by simp [z,lie_sum,lie_smul (R := k),comm]
    have qz : q z = 0 := by simpa [z,Function.comp_def] using eq
    have zero : (g + t • f) ⟨z,hz⟩ = 0 := by
      apply Prod.ext
      · change ⁅A,z⁆ + t • ⁅B,z⁆ = 0
        simpa only [D,add_lie,smul_lie (R := k)] using cz
      · change (0 : Fin 2 → k) + t • q z = 0
        rw [qz,smul_zero,add_zero]
    have zv : z = 0 := congrArg Subtype.val (mono (zero.trans (map_zero _).symm))
    exact Fintype.linearIndependent_iff.mp (show LinearIndependent k Y from li) c zv
  have bad := small.fintype_card_le_finrank
  simp at bad

end LieCharTwo.Frame
