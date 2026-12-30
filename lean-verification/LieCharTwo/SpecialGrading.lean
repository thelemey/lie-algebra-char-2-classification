import LieCharTwo.SpecialShift

namespace LieCharTwo.SpecialGrading

open Module SpecialShift FanoDirections PencilTable PencilSwitch PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {W : I → Submodule k L} {G : Grading W} {i j l : I} {v : W i}
  (p : Coeff G v) (s : DirectSum.IsInternal W)

noncomputable def total : End k L :=
  (DirectSum.toModule k I L (fun j => transform p j ∘ₗ (W j).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) s).symm.toLinearMap

omit [CharP k 2] in
theorem apply_total {x : L} (hx : x ∈ W j) : total p s x = transform p j x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) s
  have a : e.symm x = DirectSum.of (fun i => ↥(W i)) j ⟨x,hx⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W j ⟨x,hx⟩).symm
  unfold total
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,a]
  exact DirectSum.toModule_lof k (φ := fun j => transform p j ∘ₗ (W j).subtype) j ⟨x,hx⟩

theorem twice_total {x : L} (hx : x ∈ W j) : total p s (total p s x) = a p j • x := by
  rw [apply_total p s hx,← SpecialShift.double p hx]
  rw [SpecialShift.value p j x,map_add,map_smul,apply_total p s hx,
    apply_total p s (G.close _ _ _ v.property _ hx),SpecialShift.value p (i+j),SpecialShift.same,map_add,map_smul]
  rfl

variable [FiniteDimensional k L]

theorem bijective : Function.Bijective (total p s) := by
  have sur : Function.Surjective (total p s) := by
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).2]
    apply iSup_le
    intro j x hx
    exact ⟨(a p j)⁻¹ • total p s x,by rw [map_smul,twice_total p s hx,inv_smul_smul₀ (show a p j ≠ 0 from p.nz j)]⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

noncomputable def equiv := LinearEquiv.ofBijective (total p s) (bijective p s)

noncomputable def spaces (j : I) := (W j).map (equiv p s).toLinearMap

noncomputable def iso (j : I) : W j ≃ₗ[k] spaces p s j := (equiv p s).submoduleMap (W j)

theorem internal : DirectSum.IsInternal (spaces p s) := by
  let e := Submodule.orderIsoMapComap (equiv p s)
  obtain ⟨a,b⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  refine ⟨iSupIndep.map_orderIso e a,?_⟩
  change (⨆ i, e (W i)) = ⊤
  rw [← e.map_iSup,b,e.map_top]

theorem mem {x : L} (hx : x ∈ W j) : transform p j x ∈ spaces p s j :=
  ⟨x,hx,apply_total p s hx⟩

theorem lift {x : L} (hx : x ∈ spaces p s j) : ∃ y ∈ W j, transform p j y = x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,hy,(apply_total p s hy).symm⟩

noncomputable def coord (j : I) := (G.χ j + p.c j • G.χ i).comp (equiv p s).symm.toLinearMap

theorem eval {x : L} (hx : x ∈ W 0) (j : I) :
    coord p s j (transform p 0 x) = G.χ j x + p.c j * G.χ i x := by
  have t : transform p 0 x = equiv p s x := (apply_total p s hx).symm
  rw [t,coord,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  rfl

noncomputable def move : Grading (spaces p s) where
  χ := coord p s
  sqr := G.sqr
  pol := G.pol
  scale := G.scale
  restricted := G.restricted
  dim j hj := (iso p s j).finrank_eq.symm.trans (G.dim j hj)
  close := by
    intro j l x ax y ay
    obtain ⟨x,hx,rfl⟩ := lift p s ax
    obtain ⟨y,hy,rfl⟩ := lift p s ay
    have e := mem p s ((W (j+l)).add_mem ((W _).smul_mem (a p j * a p l) (G.close _ _ x hx y hy))
      (PencilSwitch.shifted G v v.property hx hy))
    rw [← SpecialShift.bracket p hx hy] at e
    exact (Submodule.smul_mem_iff _ (show a p (j+l) ≠ 0 from p.nz _)).mp e
  tor := by
    intro j x ax
    obtain ⟨x,hx,rfl⟩ := lift p s ax
    rw [SpecialShift.sqr p hx]
    exact mem p s ((W 0).add_mem ((W 0).smul_mem _ (G.tor _ _ hx))
      (G.tor _ _ (G.close _ _ _ v.property _ hx)))
  add := by
    intro x ax j l
    obtain ⟨x,hx,rfl⟩ := lift p s ax
    rw [eval p s hx,eval p s hx,eval p s hx,G.add _ hx,p.add,add_mul,add_add_add_comm]
  sep := by
    intro x ax u
    obtain ⟨x,hx,rfl⟩ := lift p s ax
    have eq (j : I) := (eval p s hx j).symm.trans (u j)
    have e := eq i
    rw [p.fixed,zero_mul,add_zero] at e
    have t := G.sep x hx (fun j => by simpa only [e,mul_zero,add_zero] using eq j)
    rw [t,map_zero]
  act := by
    intro x ax j y ay
    obtain ⟨x,hx,rfl⟩ := lift p s ax
    obtain ⟨y,hy,rfl⟩ := lift p s ay
    rw [eval p s hx,SpecialShift.tor p hx hy]

theorem image (x : W j) : (iso p s j x : L) = transform p j x := apply_total p s x.property

theorem form_move (l : I) (x y : W j) :
    form (spaces p s) (move p s).χ j l (iso p s j x) (iso p s j y) =
      G.χ l (pair p j x y) + p.c l * G.χ i (pair p j x y) := by
  change coord p s l ⁅(iso p s j x : L),(iso p s j y : L)⁆ = _
  rw [image,image,SpecialShift.bracket_same p x.property y.property]
  exact eval p s ((W 0).add_mem ((W 0).smul_mem _ (PencilSwitch.same G x.property y.property))
    (PencilSwitch.same G (G.close _ _ _ v.property _ x.property) (G.close _ _ _ v.property _ y.property))) l

theorem center (l : I) (x y : W i) :
    form (spaces p s) (move p s).χ i l (iso p s i x) (iso p s i y) = form W G.χ i l x y := by
  have t : pair p i x y = ⁅(x : L),(y : L)⁆ := by
    rw [pair,SpecialShift.a,p.fixed,add_zero,one_pow,one_smul,
      CentralRadical.abelian G (PencilSwitch.same G v.property x.property) (PencilSwitch.same G v.property y.property),add_zero]
  rw [form_move,t,diag G x.property y.property,mul_zero,add_zero]
  rfl

theorem neighbor (j : I) (x y : W j) :
    form (spaces p s) (move p s).χ j i (iso p s j x) (iso p s j y) = a p j * form W G.χ j i x y := by
  have h := G.close _ _ _ x.property _ (G.close _ _ _ v.property _ y.property)
  rw [add_left_comm,PencilSwitch.cancel,add_zero] at h
  have b := diag G v.property h
  rw [leibniz_lie,second y.property,lie_smul,map_add,map_smul,smul_eq_mul] at b
  have c := (neg_eq_of_add_eq_zero_right (twice (k := k) _)).symm.trans (neg_eq_of_add_eq_zero_right b)
  rw [form_move,p.fixed,zero_mul,add_zero,pair,map_add,map_smul,smul_eq_mul,c,← add_mul,SpecialShift.square]
  rfl

omit [CharP k 2] [FiniteDimensional k L] in
theorem transport {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : X ≃ₗ[k] Y) (F : LinearMap.BilinForm k X) (B : LinearMap.BilinForm k Y) (t : k)
    (nt : t ≠ 0) (form : ∀ x y, B (e x) (e y) = t * F x y) (nd : F.Nondegenerate) : B.Nondegenerate := by
  constructor
  · intro x hx
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [nd.1 x (fun y => (mul_eq_zero.mp ((form x y).symm.trans (hx _))).resolve_left nt),map_zero]
  intro x hx
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [nd.2 x (fun y => (mul_eq_zero.mp ((form y x).symm.trans (hx _))).resolve_left nt),map_zero]

theorem regular (h : Regular G) (ij : PencilTwist.Pair i j) :
    (form (spaces p s) (move p s).χ i j).Nondegenerate ∧
    (form (spaces p s) (move p s).χ j i).Nondegenerate :=
  ⟨transport (iso p s i) _ _ 1 one_ne_zero (fun x y => by rw [center,one_mul]) (h _ _ ij),
    transport (iso p s j) _ _ _ (p.nz j) (neighbor p s j) (h _ _ (PencilTwist.flip ij))⟩

end LieCharTwo.SpecialGrading
