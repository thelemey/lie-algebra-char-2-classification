import LieCharTwo.PencilSpectrum

namespace LieCharTwo.PencilAction

open Module PencilSpectrum

variable {k V W Z : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

/-- Data from a nondegenerate polarization on one weight. -/
structure Pencil (A : End k V) where
  form : LinearMap.BilinForm k V
  nd : form.Nondegenerate
  adj : ∀ u v, form (A u) v = form u (A v)
  q : V → k
  polar : ∀ u v, q (u+v) = q u + q v + form u v

variable {A : End k V} {B : End k W} {D : End k Z}

/-- An eigenvector pairs trivially with every different generalized eigenvalue. -/
theorem orthogonal (p : Pencil A) {x : V} {a b : k} (hx : A x = a • x) (ne : a ≠ b)
    {y : V} (hy : y ∈ A.maxGenEigenspace b) : p.form x y = 0 := by
  obtain ⟨m,_,hm⟩ := End.mem_genEigenspace.mp hy
  have step (n : ℕ) : ∀ w, ((A - b • 1)^n) w = 0 → p.form x w = 0 := by
    induction n with
    | zero => intro w hw; simp at hw; simp [hw]
    | succ n ih =>
      intro w hw
      rw [pow_succ,mul_apply_eq_comp] at hw
      have e := ih _ hw
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,
        ← p.adj,hx,LinearMap.smul_apply,smul_eq_mul,← sub_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  exact step m y hm

variable [IsAlgClosed k] [FiniteDimensional k V]

/-- A generalized eigenvector of nonzero norm exists even for a defective eigenvalue. -/
theorem nonsingular (p : Pencil A) {a : k} (ha : A.HasEigenvalue a) :
    ∃ x ∈ A.maxGenEigenspace a, p.q x ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp (End.hasEigenvalue_iff.mp ha)
  have he := End.mem_eigenspace_iff.mp hx
  have mem : x ∈ A.maxGenEigenspace a := by
    refine End.mem_genEigenspace.mpr ⟨1,le_top,?_⟩
    simp [LinearMap.mem_ker,he]
  by_contra! h
  apply nx
  have sub : (⨆ b, A.maxGenEigenspace b) ≤ LinearMap.ker (p.form x) := by
    refine iSup_le fun b y hy => ?_
    change p.form x y = 0
    by_cases hab : a = b
    · subst b
      have g := p.polar x y
      rw [h _ ((A.maxGenEigenspace a).add_mem mem hy),h _ mem,h _ hy,zero_add,zero_add] at g
      exact g.symm
    exact orthogonal p he hab hy
  rw [End.iSup_maxGenEigenspace_eq_top] at sub
  have e : x ∈ LinearMap.ker p.form := LinearMap.mem_ker.mpr (by
    ext y; exact sub (x := y) trivial)
  rw [p.nd.ker_eq_bot] at e
  exact e

/-- The derivation rule (206.1) and the restricted square on the adjacent weight. -/
structure Mixed (A : End k V) (B : End k W) (D : End k Z) where
  p : Pencil A
  mul : V →ₗ[k] W →ₗ[k] Z
  back : V →ₗ[k] Z →ₗ[k] W
  square : ∀ x y, back x (mul x y) = p.q x • y
  rule : ∀ x y, D (mul x y) = mul (A x) y + mul x (B y)

theorem translate (m : Mixed A B D) {a b : k} (ha : A.HasEigenvalue a) (hb : B.HasEigenvalue b) :
    D.HasEigenvalue (a+b) := by
  obtain ⟨x,hx,nx⟩ := nonsingular m.p ha
  obtain ⟨r,_,hr⟩ := End.mem_genEigenspace.mp hx
  obtain ⟨y,hy,ny⟩ := (Submodule.ne_bot_iff _).mp (End.hasEigenvalue_iff.mp hb)
  have he := End.mem_eigenspace_iff.mp hy
  have step (u : V) : (D - (a+b) • 1) (m.mul u y) = m.mul ((A - a • 1) u) y := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,m.rule,he,
      map_smul,map_sub,add_smul,LinearMap.add_apply]
    abel
  have act (n : ℕ) (u : V) : ((D - (a+b) • 1)^n) (m.mul u y) = m.mul (((A - a • 1)^n) u) y := by
    induction n generalizing u with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,step,ih]
  apply End.hasEigenvalue_of_hasGenEigenvalue (k := r)
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨m.mul x y,End.mem_genEigenspace_nat.mpr ?_,?_⟩
  · rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp hr,map_zero,LinearMap.zero_apply]
  · intro e
    have g := m.square x y
    rw [e,map_zero] at g
    exact (smul_ne_zero nx ny) g.symm

noncomputable def labels (A : End k V) := A.finite_hasEigenvalue.toFinset

omit [IsAlgClosed k] in
@[simp]
theorem mem {a : k} : a ∈ labels A ↔ A.HasEigenvalue a := Set.Finite.mem_toFinset _

variable [FiniteDimensional k W] [FiniteDimensional k Z]

theorem plane (m : Mixed A B D) (n : Mixed B D A) (p : Mixed D A B) :
    Plane (labels A) (labels B) (labels D) := by
  simp only [Plane,mem]
  exact ⟨fun _ ha _ hb => translate m ha hb,fun _ hb _ hd => translate n hb hd,
    fun _ hd _ ha => translate p hd ha⟩

omit [IsAlgClosed k] [FiniteDimensional k V] in
theorem reciprocal {E : End k V} (left : ∀ x, E (A x) = x) {a : k} (ha : A.HasEigenvalue a) :
    a ≠ 0 ∧ E.HasEigenvalue a⁻¹ := by
  obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp (End.hasEigenvalue_iff.mp ha)
  have t := left x
  rw [End.mem_eigenspace_iff.mp hx,map_smul] at t
  have ne : a ≠ 0 := by intro e; rw [e,zero_smul] at t; exact nx t.symm
  exact ⟨ne,End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨End.mem_eigenspace_iff.mpr (by simpa [smul_smul,ne] using congrArg (a⁻¹ • ·) t),nx⟩⟩

omit [IsAlgClosed k] in
theorem inverse [DecidableEq k] {E : End k V} (left : ∀ x, E (A x) = x)
    (right : ∀ x, A (E x) = x) : labels E = (labels A).image Inv.inv := by
  ext a
  rw [mem,Finset.mem_image]
  constructor
  · intro h; exact ⟨_,mem.mpr (reciprocal right h).2,inv_inv _⟩
  · rintro ⟨b,hb,rfl⟩; exact (reciprocal left (mem.mp hb)).2

theorem inhabited [Nontrivial V] (A : End k V) : (labels A).Nonempty := by
  obtain ⟨a,ha⟩ := End.exists_eigenvalue A
  exact ⟨a,mem.mpr ha⟩

/-- Note 206, §§1–2. No semisimplicity assumption on any of the pencils. -/
theorem bound [CharP k 2] [Nontrivial W] {U Y : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k U] [FiniteDimensional k Y] [Nontrivial U]
    {E : End k V} {F : End k U} {G : End k Y}
    (left : ∀ x, E (A x) = x) (right : ∀ x, A (E x) = x)
    (m : Mixed A B D) (n : Mixed B D A) (p : Mixed D A B)
    (u : Mixed E F G) (v : Mixed F G E) (w : Mixed G E F) : (labels A).card ≤ 2 := by
  classical
  apply PencilSpectrum.bound (E := labels F) (F := labels G) _ (plane m n p) _ (inhabited B) (inhabited F)
  · intro h; exact (reciprocal left (mem.mp h)).1 rfl
  · rw [← inverse left right]; exact plane u v w

end LieCharTwo.PencilAction
