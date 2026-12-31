import LieCharTwo.PencilOpen

namespace LieCharTwo.SwitchOpen

open Module LinearMap Filter PencilOpen

variable {k V W I : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Fintype I]

theorem independent (f : k → I → V) (poly : ∀ i, Curve k 1 (fun t => f t i))
    {a : k} (h : LinearIndependent k (f a)) :
    ∀ᶠ t : k in cofinite, LinearIndependent k (f t) := by
  classical
  obtain ⟨p,hp⟩ := (Finsupp.lcoeFun.comp h.repr).exists_extend
  have act (i j) : p (f a i) j = if i = j then 1 else 0 := by
    let x : Submodule.span k (Set.range (f a)) := ⟨f a i,Submodule.subset_span ⟨i,rfl⟩⟩
    change ((p.comp (Submodule.subtype _)) x) j = _
    rw [hp,comp_apply,h.repr_eq_single i x rfl]
    change Finsupp.single i (1 : k) j = _
    by_cases e : i = j
    · subst j; simp
    simp [e,Ne.symm e]
  choose m e using fun i j => (poly i).eval (.inl rfl) ((proj j).comp p)
  let A (t : k) := Matrix.of (fun i j => p (f t i) j)
  let M := Matrix.of m
  have ev (t : k) : Polynomial.eval t M.det = (A t).det := by
    change Polynomial.evalRingHom t M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (e i j t).symm.trans (pow_one _)
  have init : A a = 1 := by ext i j; simp [A,act,Matrix.one_apply]
  have ne : M.det ≠ 0 := by
    intro w
    have r := ev a
    rw [w,Polynomial.eval_zero,init,Matrix.det_one] at r
    exact zero_ne_one r
  apply eventually_cofinite.mpr
  apply (Polynomial.finite_setOfPred_isRoot ne).subset
  intro t bad
  change Polynomial.eval t M.det = 0
  rw [ev]
  by_contra v
  apply bad
  apply LinearIndependent.of_comp p
  exact Matrix.linearIndependent_rows_of_det_ne_zero v

theorem injective [FiniteDimensional k V] (f : k → V →ₗ[k] W)
    (poly : ∀ v, Curve k 1 (fun t => f t v)) {a : k} (h : Function.Injective (f a)) :
    ∀ᶠ t : k in cofinite, Function.Injective (f t) := by
  let b := Module.finBasis k V
  have g : LinearIndependent k (fun i => f a (b i)) :=
    b.linearIndependent.map' _ (ker_eq_bot.mpr h)
  filter_upwards [independent (fun t i => f t (b i)) (fun i => poly _) g] with t u
  apply (injective_iff_map_eq_zero _).mpr
  intro x r
  have p := b.sum_repr x
  have e : ∑ i, b.repr x i • f t (b i) = 0 := by
    simpa only [map_sum,map_smul,r] using congrArg (f t) p
  have z := Fintype.linearIndependent_iff.mp u (fun i => b.repr x i) e
  rw [← p]; simp [z]

end LieCharTwo.SwitchOpen
