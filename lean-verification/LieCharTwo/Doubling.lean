import LieCharTwo.Hurwitz

namespace LieCharTwo.Hurwitz
open Module LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (A : Hurwitz k V)

structure Table (k U : Type*) where
  one : U
  mul : U → U → U
  form : U → U → k

variable {U : Type*} [AddCommGroup U] [Module k U]

structure Copy (T : Table k U) where
  f : U →ₗ[k] V
  one : f T.one = A.o
  mul : ∀ x y, f (T.mul x y) = A.m (f x) (f y)
  form : ∀ x y, A.b (f x) (f y) = T.form x y
  nd : ∀ x, (∀ y, A.b (f x) (f y) = 0) → x = 0

def plane (k : Type*) [Field k] : Table k (k × k) where
  one := (1,0)
  mul x y := (x.1*y.1,x.1*y.2+x.2*y.1+x.2*y.2)
  form x y := x.1*y.2+x.2*y.1

variable [CharP k 2]

theorem base [IsAlgClosed k] : Nonempty (A.Copy (plane k)) := by
  obtain ⟨e,he,ee⟩ := A.trace_one
  let f : k × k →ₗ[k] V := (LinearMap.fst k k k).smulRight A.o + (LinearMap.snd k k k).smulRight e
  have ev (x : k × k) : f x = x.1 • A.o + x.2 • e := rfl
  have pair (x y : k × k) : A.b (f x) (f y) = x.1*y.2+x.2*y.1 := by
    simp [ev,A.alt,he,A.toPolar.sym A.o e]
  refine ⟨⟨f,by simp [ev,plane],?_,pair,?_⟩⟩
  · intro x y
    simp [ev,plane,A.left,A.right,ee,smul_smul,add_smul,smul_add]; abel
  · intro x h
    apply Prod.ext
    · simpa [pair] using h (0,1)
    · simpa [pair] using h (1,0)

variable {A} {T : Table k U} (C : A.Copy T)

omit [CharP k 2] in
theorem Copy.inj : Function.Injective C.f := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x hx; apply C.nd; intro y; simp [hx]

omit [CharP k 2] in
theorem Copy.perp [FiniteDimensional k U] [FiniteDimensional k V] [IsAlgClosed k]
    (lt : finrank k U < finrank k V) : ∃ v, A.q v = 1 ∧ ∀ x, A.b v (C.f x) = 0 := by
  let p : V →ₗ[k] Module.Dual k U := (LinearMap.dualMap C.f).comp A.b
  have ev (v : V) (x : U) : p v x = A.b v (C.f x) := rfl
  have inj : Function.Injective (p.comp C.f) := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x h; apply C.nd; exact fun y => DFunLike.congr_fun h y
  have sur : Function.Surjective (p.comp C.f) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj
  have g : ∃ v ∈ ker p, A.q v ≠ 0 := by
    by_contra! h
    have g : Function.Injective p := by
      apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      have m : v ∈ ker p := hv
      apply A.nd; intro w
      obtain ⟨x,hx⟩ := sur (p w)
      change p (C.f x) = p w at hx
      have hw : w - C.f x ∈ ker p := by rw [mem_ker,map_sub,hx,sub_self]
      have t := h _ ((ker p).add_mem m hw)
      rw [A.add,h _ m,h _ hw,zero_add,zero_add,map_sub,← ev,hv,LinearMap.zero_apply,sub_zero] at t
      exact t
    have d := LinearMap.finrank_le_finrank_of_injective g
    simp at d; omega
  obtain ⟨v,hv,ne⟩ := g
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (A.q v)⁻¹ (n := 2) (by decide)
  refine ⟨c • v,by rw [A.scale,hc,inv_mul_cancel₀ ne],fun x => ?_⟩
  rw [← ev,map_smul,mem_ker.mp hv,smul_zero,LinearMap.zero_apply]

def conj (T : Table k U) (x : U) := T.form x T.one • T.one - x

def twice (T : Table k U) : Table k (U × U) where
  one := (T.one,0)
  mul x y := (T.mul x.1 y.1 + T.mul (conj T y.2) x.2,T.mul y.2 x.1 + T.mul x.2 (conj T y.1))
  form x y := T.form x.1 y.1 + T.form x.2 y.2

omit [CharP k 2] in
theorem Copy.conj (x : U) : C.f (Hurwitz.conj T x) = A.bar (C.f x) := by
  rw [Hurwitz.conj,map_sub,map_smul,← C.form,C.one,bar]

theorem Copy.step [FiniteDimensional k U] [FiniteDimensional k V] [IsAlgClosed k]
    (lt : finrank k U < finrank k V) (D : A.Copy T) : Nonempty (A.Copy (twice T)) := by
  obtain ⟨v,qv,h⟩ := D.perp lt
  have vo : A.b v A.o = 0 := by rw [← D.one,h]
  have orth (x y : U) : A.b (D.f x) (A.m (D.f y) v) = 0 := by
    rw [A.toPolar.sym,A.adjL,← D.conj,← D.mul,h]
  have oh (x : U) : A.b (A.m (D.f x) v) A.o = 0 := by rw [A.toPolar.sym,← D.one,orth]
  let f : U × U →ₗ[k] V := D.f.comp (LinearMap.fst k U U) +
    (A.m.flip v).comp (D.f.comp (LinearMap.snd k U U))
  have ev (x : U × U) : f x = D.f x.1 + A.m (D.f x.2) v := rfl
  have pair (x y : U × U) : A.b (f x) (f y) = A.b (D.f x.1) (D.f y.1) + A.b (D.f x.2) (D.f y.2) := by
    rw [ev,ev,map_add A.b,LinearMap.add_apply,map_add,map_add,orth,A.rightB,qv,one_mul,
      A.toPolar.sym (A.m _ v) (D.f y.1),orth,zero_add,add_zero]
  refine ⟨⟨f,by simp [ev,twice,D.one],?_,?_,?_⟩⟩
  · intro x y
    simp only [twice,ev,map_add,LinearMap.add_apply,D.mul,D.conj]
    rw [A.doubleL vo (h _) (oh _) (orth _ _),A.doubleR vo (h _),A.doubleD vo qv (oh _) (orth _ _)]
    abel
  · intro x y; rw [pair,D.form,D.form]; rfl
  · intro x hx
    apply Prod.ext
    · apply D.nd; intro y; simpa [pair] using hx (y,0)
    · apply D.nd; intro y; simpa [pair] using hx (0,y)

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
  {D : Hurwitz k W}

def Matches (A : Hurwitz k V) (D : Hurwitz k W) : Prop :=
  ∃ e : V ≃ₗ[k] W, (∀ x y, e (A.m x y) = D.m (e x) (e y)) ∧ ∀ x y, D.b (e x) (e y) = A.b x y

omit [CharP k 2] in
theorem match_table [FiniteDimensional k U] (c : A.Copy T) (d : D.Copy T)
    (dv : finrank k U = finrank k V) (dw : finrank k U = finrank k W) : A.Matches D := by
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dv).mp c.inj
  let l := LinearEquiv.ofBijective c.f ⟨c.inj,sur⟩
  let r := LinearEquiv.ofBijective d.f ⟨d.inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dw).mp d.inj⟩
  let e := l.symm.trans r
  have t (x : U) : e (c.f x) = d.f x := by
    change r (l.symm (l x)) = r x
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨e,?_,?_⟩ <;> intro x y <;> obtain ⟨a,rfl⟩ := sur x <;> obtain ⟨b,rfl⟩ := sur y
  · rw [← c.mul,t,t,t,d.mul]
  · rw [t,t,d.form,c.form]

theorem unique [IsAlgClosed k] (A : Hurwitz k V) (D : Hurwitz k W)
    (dim : finrank k V = finrank k W) (h : finrank k V ∈ ({2,4,8} : Finset ℕ)) : A.Matches D := by
  obtain ⟨c⟩ := A.base
  obtain ⟨d⟩ := D.base
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h
  · exact match_table c d (by simp [finrank_prod,h]) (by simp [finrank_prod,← dim,h])
  obtain ⟨a⟩ := Copy.step (by simp [finrank_prod]; omega) c
  obtain ⟨b⟩ := Copy.step (by simp [finrank_prod]; omega) d
  rcases h with h | h
  · exact match_table a b (by simp [finrank_prod,h]) (by simp [finrank_prod,← dim,h])
  obtain ⟨u⟩ := Copy.step (by simp [finrank_prod]; omega) a
  obtain ⟨v⟩ := Copy.step (by simp [finrank_prod]; omega) b
  exact match_table u v (by simp [finrank_prod,h]) (by simp [finrank_prod,← dim,h])

end LieCharTwo.Hurwitz
