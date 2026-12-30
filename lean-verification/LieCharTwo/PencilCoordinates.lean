import LieCharTwo.PencilPlanes

namespace LieCharTwo.PencilCoordinates

open Module FanoDirections PencilLabels PencilTwist PencilAction PencilPlanes

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {i j l r s : I}

/-- The polarizations j([x,y]) on a single weight i. -/
structure Family (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (i : I) where
  F : I → LinearMap.BilinForm k V
  add : ∀ a b x y, F (a+b) x y = F a x y + F b x y
  diag : ∀ x y, F i x y = 0
  sym : ∀ a x y, F a x y = F a y x
  nd : ∀ a, Pair i a → (F a).Nondegenerate

variable [FiniteDimensional k V] (p : Family k V i)

noncomputable def op (j l : I) : End k V := by
  classical
  exact if h : Pair i j then ((p.F j).toDual (p.nd j h)).symm.toLinearMap.comp (p.F l) else 0

theorem eval (h : Pair i j) (l : I) (x y : V) : p.F j (op p j l x) y = p.F l x y := by
  unfold op
  rw [dite_eq_left h]
  exact DFunLike.congr_fun (((p.F j).toDual (p.nd j h)).apply_symm_apply (p.F l x)) y

theorem adjoint (h : Pair i j) (l : I) (x y : V) :
    p.F j (op p j l x) y = p.F j x (op p j l y) := by
  rw [eval p h,p.sym j x,eval p h,p.sym l]

theorem undo (h : Pair i j) (g : Pair i l) (x : V) : op p l j (op p j l x) = x := by
  apply LinearMap.ker_eq_bot.mp (p.nd _ g).ker_eq_bot
  ext y
  rw [eval p g,eval p h]

theorem first (h : PencilLabels.Free i j l) : Pair i j := ⟨h.1,h.2.1,h.2.2.2.1⟩

structure Ray (i : I) (u : I → k) : Prop where
  add : ∀ a b, u (a+b) = u a + u b
  diag : u i = 0
  nz : ∀ a, Pair i a → u a ≠ 0

/-- Recover a common eigenvector for all coordinates from a single eigenvalue. -/
theorem direction (h : PencilLabels.Free i j l) {t : k} (ht : (op p j l).HasEigenvalue t) :
    ∃ u : I → k, Ray i u ∧ u l / u j = t ∧
      ∀ a b, Pair i a → (op p a b).HasEigenvalue (u b / u a) := by
  obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp (End.hasEigenvalue_iff.mp ht)
  have he := End.mem_eigenspace_iff.mp hx
  have inj := LinearMap.ker_eq_bot.mp (p.nd _ (first h)).ker_eq_bot
  obtain ⟨y,hy⟩ : ∃ y, p.F j x y ≠ 0 := by
    by_contra! e
    exact nx (inj (by ext y; simp [e]))
  let u := fun a => p.F a x y / p.F j x y
  have add : ∀ a b, u (a+b) = u a + u b := by intros; simp [u,p.add,add_div]
  have diag : u i = 0 := by simp [u,p.diag]
  have one : u j = 1 := div_self hy
  have act (z : V) : p.F l x z = t * p.F j x z := by
    rw [← eval p (first h) l,he,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have val : u l = t := by simp [u,act,hy]
  have prop (a : I) (z : V) : p.F a x z = u a * p.F j x z := by
    exact congrFun (extend h (fun b => p.F b x z) (fun b => u b * p.F j x z)
      (fun _ _ => p.add _ _ _ _) (by intros; simp only [add,add_mul])
      (by simp [diag,p.diag]) (by simp [one]) (by simp [val,act])) a
  have nz (a : I) (ha : Pair i a) : u a ≠ 0 := by
    intro eq
    apply nx
    apply LinearMap.ker_eq_bot.mp (p.nd _ ha).ker_eq_bot
    ext z
    simp [prop a z,eq]
  refine ⟨u,⟨add,diag,nz⟩,by simp [one,val],?_⟩
  intro a b ha
  refine End.hasEigenvalue_of_hasEigenvector (x := x) ⟨End.mem_eigenspace_iff.mpr ?_,nx⟩
  apply LinearMap.ker_eq_bot.mp (p.nd _ ha).ker_eq_bot
  ext z
  rw [eval p ha,map_smul,LinearMap.smul_apply,smul_eq_mul,prop b,prop a,← mul_assoc,div_mul_cancel₀ _ (nz _ ha)]

variable {u v : I → k}

omit [FiniteDimensional k V] in
theorem coefficients (h : PencilLabels.Free i j l) (d : Ray i u) (r : I) :
    ∃ a b : k, (∀ x y, p.F r x y = a * p.F j x y + b * p.F l x y) ∧
      u r = a * u j + b * u l := by
  have z (x y : V) : p.F 0 x y = 0 := by simpa using p.add 0 0 x y
  have t : u 0 = 0 := by simpa using d.add 0 0
  rcases cover _ _ _ h r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,by simp [z],by simp [t]⟩
  · exact ⟨0,0,by simp [p.diag],by simp [d.diag]⟩
  · exact ⟨1,0,by simp,by simp⟩
  · exact ⟨0,1,by simp,by simp⟩
  · exact ⟨1,0,by simp [p.add,p.diag],by simp [d.add,d.diag]⟩
  · exact ⟨0,1,by simp [p.add,p.diag],by simp [d.add,d.diag]⟩
  · exact ⟨1,1,by simp [p.add],by simp [d.add]⟩
  · exact ⟨1,1,by simp [p.add,p.diag],by simp [d.add,d.diag]⟩

theorem transfer (h : PencilLabels.Free i j l) (g : Pair i r) (s : I) (d : Ray i u) :
    (op p j l).maxGenEigenspace (u l / u j) ≤ (op p r s).maxGenEigenspace (u s / u r) := by
  obtain ⟨a,b,ab,ur⟩ := coefficients p h d r
  obtain ⟨c,e,ce,us⟩ := coefficients p h d s
  have eq (x y : V) : p.F j (a • x + b • op p j l x) y = p.F r x y := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,eval p (first h),ab]
  apply PencilChange.change (a := a) (b := b) (c := c) (d := e)
  · intro x y he
    apply LinearMap.ker_eq_bot.mp (p.nd _ g).ker_eq_bot
    ext z
    rw [← eq,← eq,show a • x + b • op p j l x = a • y + b • op p j l y from he]
  · intro x
    apply LinearMap.ker_eq_bot.mp (p.nd _ (first h)).ker_eq_bot
    ext y
    rw [eq,eval p g,ce]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,eval p (first h)]
  · have j0 := d.nz _ (first h)
    have r0 := d.nz _ g
    field_simp
    rw [ur,us]
    ring

/-- The subspace attached to a ray does not depend on either coordinate. -/
theorem invariant (h : PencilLabels.Free i j l) (g : PencilLabels.Free i r s) (d : Ray i u) :
    (op p j l).maxGenEigenspace (u l / u j) = (op p r s).maxGenEigenspace (u s / u r) :=
  le_antisymm (transfer p h (first g) _ d) (transfer p g (first h) _ d)

theorem distinguish (h : PencilLabels.Free i j l) (r s : I)
    (d : Ray i u) (e : Ray i v) (eq : u l / u j = v l / v j) : u s / u r = v s / v r := by
  have same := extend h (fun a => u a / u j) (fun a => v a / v j)
    (by intros; simp only [d.add,add_div]) (by intros; simp only [e.add,add_div])
    (by simp [d.diag,e.diag]) (by simp [d.nz _ (first h),e.nz _ (first h)]) eq
  have t := congrArg (fun f : I → k => f s / f r) same
  simpa [div_div_div_cancel_right₀ (d.nz _ (first h)),div_div_div_cancel_right₀ (e.nz _ (first h))] using t

end LieCharTwo.PencilCoordinates
