import LieCharTwo.IsotropicFlag

namespace LieCharTwo.PencilChains

open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {B : LinearMap.BilinForm k V} {N : End k V}

/-- Both B and B(N-, -) are alternating. -/
structure Paired (B : LinearMap.BilinForm k V) (N : End k V) : Prop where
  nd : B.Nondegenerate
  alt : ∀ x, B x x = 0
  next : ∀ x, B (N x) x = 0
  adj : ∀ x y, B (N x) y = B x (N y)

theorem alternating (p : Paired B N) (n : ℕ) (x : V) : B ((N^n) x) x = 0 := by
  match n with
  | 0 => simpa using p.alt x
  | 1 => simpa using p.next x
  | n+2 =>
    rw [pow_succ',mul_apply_eq_comp,p.adj,pow_succ,mul_apply_eq_comp]
    exact alternating p n (N x)

variable [FiniteDimensional k V]

/-- A nonzero top power pairs two chains. Each step down the image filtration
loses at least two dimensions, over any field. -/
theorem drop (p : Paired B N) {m : ℕ} (nz : N^m ≠ 0) (z : N^(m+1) = 0)
    (n : ℕ) (le : n ≤ m) :
    finrank k (range (N^(n+1))) + 2 ≤ finrank k (range (N^n)) := by
  obtain ⟨x,y,h⟩ : ∃ x y, B ((N^m) x) y ≠ 0 := by
    by_contra! e
    apply nz
    ext x
    exact p.nd.1 _ (e x)
  have rev : B ((N^m) y) x ≠ 0 := by
    intro eq
    have g := alternating p m (x+y)
    simp only [map_add,LinearMap.add_apply,alternating p,eq,zero_add,add_zero] at g
    exact h g
  let test : V → V →ₗ[k] k := fun a => (B.flip a).comp (N^(m-n))
  have pair (a u : V) : test a ((N^n) u) = B ((N^m) u) a := by
    change B ((N^(m-n)) ((N^n) u)) a = _
    rw [← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel le]
  have kill (a : V) : range (N^(n+1)) ≤ ker (test a) := by
    rintro _ ⟨v,rfl⟩
    change B ((N^(m-n)) ((N^(n+1)) v)) a = 0
    rw [← mul_apply_eq_comp,← pow_add,← add_assoc,Nat.sub_add_cancel le,z]
    simp
  let U := range (N^n) ⊓ ker (test x)
  have lo : range (N^(n+1)) < U := by
    refine lt_of_le_not_ge (le_inf ?_ (kill x)) ?_
    · rintro _ ⟨v,rfl⟩
      exact ⟨N v,by rw [pow_succ,mul_apply_eq_comp]⟩
    · intro sub
      have hx : (N^n) x ∈ U := ⟨⟨x,rfl⟩,mem_ker.mpr ((pair x x).trans (alternating p m x))⟩
      exact h ((pair y x).symm.trans (mem_ker.mp (kill y (sub hx))))
  have hi : U < range (N^n) := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro sub
    have hy : (N^n) y ∈ U := sub ⟨y,rfl⟩
    exact rev ((pair x y).symm.trans (mem_ker.mp hy.2))
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt lo))
    (Submodule.finrank_lt_finrank_of_lt hi))

omit [FiniteDimensional k V] in
theorem last (nil : IsNilpotent N) {n : ℕ} (h : N^n ≠ 0) :
    ∃ m, n ≤ m ∧ N^m ≠ 0 ∧ N^(m+1) = 0 := by
  obtain ⟨r,hr⟩ := nil
  induction r with
  | zero => exact (h (pow_eq_zero_of_le (Nat.zero_le n) hr)).elim
  | succ r ih =>
    by_cases z : N^r = 0
    · exact ih z
    exact ⟨r,by by_contra! e; exact h (pow_eq_zero_of_le e hr),z,hr⟩

theorem length_bound (p : Paired B N) (nil : IsNilpotent N) {n : ℕ} (h : N^n ≠ 0) :
    2*(n+1) ≤ finrank k V := by
  obtain ⟨m,le,nz,z⟩ := last nil h
  have step (i : ℕ) (g : i ≤ m+1) : finrank k (range (N^i)) + 2*i ≤ finrank k V := by
    induction i with
    | zero => simpa using (N^0).finrank_range_le
    | succ i ih =>
      have t := drop p nz z i (by omega)
      specialize ih (by omega)
      omega
  have t := step (m+1) le_rfl
  omega

/-- Note 207, §2. No genericity of the torus is needed here. -/
theorem fourth (p : Paired B N) (nil : IsNilpotent N) (dim : finrank k V ≤ 8) : N^4 = 0 := by
  by_contra h
  have := length_bound p nil h
  omega

theorem square_rank (p : Paired B N) (nil : IsNilpotent N) (dim : finrank k V = 8)
    (nz : N^2 ≠ 0) : 2 ≤ finrank k (range (N^2)) ∧ finrank k (range (N^2)) ≤ 4 ∧
      (N^3 ≠ 0 → finrank k (range (N^2)) = 4) := by
  obtain ⟨m,le,ne,z⟩ := last nil nz
  have t := drop p ne z 0 (by omega)
  have u := drop p ne z 1 (by omega)
  have v := drop p ne z 2 le
  rw [show (0:ℕ)+1 = 1 by rfl] at t
  rw [show (1:ℕ)+1 = 2 by rfl] at u
  rw [show (2:ℕ)+1 = 3 by rfl] at v
  have d := (N^0).finrank_range_le
  refine ⟨by omega,by omega,fun big => ?_⟩
  have w := drop p big (fourth p nil dim.le) 3 le_rfl
  omega

/-- Pass to a complement of the radical of B(N^n-, -). -/
theorem even_rank (p : Paired B N) (n : ℕ) : Even (finrank k (range (N^n))) := by
  let D := N^n
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl (ker D)
  have dim : finrank k (range D) = finrank k Y := by
    have := Submodule.finrank_add_eq_of_isCompl hY
    have := D.finrank_range_add_finrank_ker
    omega
  let G := B.comp D LinearMap.id
  have alt : G.IsAlt := alternating p n
  let F : LinearMap.BilinForm k Y := G.restrict Y
  have fa : F.IsAlt := fun x => alt.self_eq_zero x.val
  have nondeg (x : Y) (hx : ∀ y, F x y = 0) : x = 0 := by
    apply Subtype.ext
    apply (Submodule.disjoint_def.mp hY.disjoint) _ _ x.2
    apply LinearMap.mem_ker.mpr
    apply p.nd.1
    intro y
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp
      (by rw [hY.sup_eq_top]; trivial : y ∈ ker D ⊔ Y)
    have eq : G x.val u = 0 := alt.isRefl _ _ (by
      change B (D u) x.val = 0
      rw [mem_ker.mp hu,map_zero,LinearMap.zero_apply])
    change G x.val (u+w) = 0
    rw [map_add,eq,zero_add]
    exact hx ⟨w,hw⟩
  have nd : F.Nondegenerate := ⟨nondeg,fun x hx => nondeg x fun y => fa.isRefl _ _ (hx y)⟩
  have h : StrictFamily (fun _ : Unit => (0 : End k Y)) := by
    refine ⟨fun n => if n = 0 then ⊥ else ⊤,by simp,⟨1,by simp⟩,?_⟩
    intros; exact Submodule.zero_mem _
  rw [dim]
  exact h.even fa nd (by intros; simp)

theorem dichotomy (p : Paired B N) (nil : IsNilpotent N) (dim : finrank k V = 8)
    (nz : N^2 ≠ 0) : (finrank k (range (N^2)) = 2 ∧ N^3 = 0) ∨ finrank k (range (N^2)) = 4 := by
  obtain ⟨lo,hi,top⟩ := square_rank p nil dim nz
  obtain ⟨r,hr⟩ := even_rank p 2
  by_cases g : N^3 = 0
  · rw [g, and_iff_left rfl]
    omega
  exact Or.inr (top g)

end LieCharTwo.PencilChains
