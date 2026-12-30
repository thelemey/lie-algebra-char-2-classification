import LieCharTwo.PencilZero

namespace LieCharTwo.Note207

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) (p : Base (table G h))
  (s : DirectSum.IsInternal W) {i j : I} {x y : L}

noncomputable def total (s : DirectSum.IsInternal W) : End k L :=
  (DirectSum.toModule k I L (fun i => (W i).subtype ∘ₗ mainOp p i)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) s).symm.toLinearMap

theorem value (u : W i) : total G h p s u = mainOp p i u := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) s
  have a : e.symm (u : L) = DirectSum.of (fun i => ↥(W i)) i u :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W i u).symm
  unfold total
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,a]
  exact DirectSum.toModule_lof k (φ := fun i => (W i).subtype ∘ₗ mainOp p i) i u

theorem preserve (hx : x ∈ W i) : total G h p s x ∈ W i :=
  (value G h p s ⟨x,hx⟩).symm ▸ (mainOp p i ⟨x,hx⟩).property

theorem tor (hx : x ∈ W 0) : total G h p s x = 0 := by
  simpa [mainOp,axis,Pair] using value G h p s (i := 0) ⟨x,hx⟩

variable [IsAlgClosed k]

theorem homogeneous (hx : x ∈ W i) (hy : y ∈ W j) :
    total G h p s ⁅x,y⁆ = ⁅total G h p s x,y⁆ + ⁅x,total G h p s y⁆ := by
  by_cases a : i = 0
  · subst i
    rw [tor G h p s hx,zero_lie,zero_add,G.act _ hx _ _ hy,map_smul,
      G.act _ hx _ _ (preserve G h p s hy)]
  by_cases b : j = 0
  · subst j
    rw [tor G h p s hy,lie_zero,add_zero,PencilJacobi.symm (k := k) x y,
      PencilJacobi.symm (k := k) _ y,G.act _ hy _ _ hx,map_smul,
      G.act _ hy _ _ (preserve G h p s hx)]
  by_cases e : i = j
  · subst j
    rw [tor G h p s (same G hx hy)]
    symm
    apply G.sep _ ((W 0).add_mem (same G (preserve G h p s hx) hy) (same G hx (preserve G h p s hy)))
    intro r
    have t := PencilGeneric.diagonal p G.dim (good G h p) a r ⟨x,hx⟩ ⟨y,hy⟩
    rw [← value G h p s,← value G h p s] at t
    exact t
  have ij : Pair i j := ⟨a,b,e⟩
  have t := PencilGeneric.mixed p G.dim (good G h p) ij ⟨x,hx⟩ ⟨y,hy⟩
  simpa only [Submodule.coe_add,PencilTable.mul,LinearMap.mk₂_apply,← value G h p s] using
    congrArg Subtype.val t

theorem leibniz (x y : L) :
    total G h p s ⁅x,y⁆ = ⁅total G h p s x,y⁆ + ⁅x,total G h p s y⁆ := by
  have all (v : L) : v ∈ ⨆ i, W i := by rw [s.submodule_iSup_eq_top]; trivial
  let E (u v : L) := total G h p s ⁅u,v⁆ = ⁅total G h p s u,v⁆ + ⁅u,total G h p s v⁆
  refine Submodule.iSup_induction W (motive := fun u => E u y) (all x) ?_ ?_ ?_ <;> unfold E
  · intro i u hu
    refine Submodule.iSup_induction W (motive := E u) (all y) ?_ ?_ ?_ <;> unfold E
    · intro j v hv
      exact homogeneous G h p s hu hv
    · simp
    · intro a b ha hb
      rw [lie_add,map_add,map_add,lie_add,lie_add,ha,hb]
      abel
  · simp
  · intro a b ha hb
    rw [add_lie,map_add,map_add,add_lie,add_lie,ha,hb]
    abel

noncomputable def derivation (s : DirectSum.IsInternal W) : LieDerivation k L L where
  toLinearMap := total G h p s
  leibniz' x y := by rw [leibniz G h p s,sub_eq_add_neg,lie_skew,add_comm]

theorem nil (x : L) : total G h p s (total G h p s x) = 0 := by
  have all : x ∈ ⨆ i, W i := by rw [s.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction W (motive := fun y => total G h p s (total G h p s y) = 0) all ?_ ?_ ?_
  · intro i x hx
    by_cases z : i = 0
    · subst i
      rw [tor G h p s hx,map_zero]
    have e := PencilSmall.zero p G.dim (PencilGeneric.small p G.dim (good G h p)) z
    have t := DFunLike.congr_fun e (⟨x,hx⟩ : W i)
    simpa only [M,sq,mul_apply_eq_comp,← value G h p s,LinearMap.zero_apply,Submodule.coe_zero] using
      congrArg Subtype.val t
  · simp
  · intro u v a b
    rw [map_add,map_add,a,b,add_zero]

/-- The full statement, including the global derivation for each normalization. -/
theorem for_base (s : DirectSum.IsInternal W) : ∃ D : LieDerivation k L L,
    (∀ x ∈ W 0, D x = 0) ∧ (∀ x : L, D (D x) = 0) ∧
    ∀ i j l, PencilLabels.Free i j l → (N p i j l)^2 = 0 ∧
      ∀ x : W i, D x = (N p i j l x : L) := by
  refine ⟨derivation G h p s,fun _ hx => tor G h p s hx,nil G h p s,fun i j l g =>
    ⟨note207 G h p g,fun x => ?_⟩⟩
  rw [PencilZero.unique G h p g]
  exact value G h p s x

theorem note (s : DirectSum.IsInternal W) : ∃ (b : Base (table G h)) (D : LieDerivation k L L),
    (∀ x ∈ W 0, D x = 0) ∧ (∀ x : L, D (D x) = 0) ∧ ∀ i j l, PencilLabels.Free i j l →
      (N b i j l)^2 = 0 ∧ ∀ x : W i, D x = (N b i j l x : L) := by
  obtain ⟨b⟩ := exists_base (table G h)
  exact ⟨b,for_base G h b s⟩

end LieCharTwo.Note207
