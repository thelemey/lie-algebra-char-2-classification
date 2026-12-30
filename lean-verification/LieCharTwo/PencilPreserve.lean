import LieCharTwo.PencilLabelPath

namespace LieCharTwo.PencilPreserve

open Module Filter FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilGeneric PencilMaximum PencilOpen PencilLabelPath

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) {c i j l r : I}
  (v : L) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0) (hv : v ∈ W c)

def perturb (i j : I) : LinearMap.BilinForm k (W i) :=
  LinearMap.mk₂ k (fun x y => G.χ j ⁅⁅v,(x : L)⁆,⁅v,(y : L)⁆⁆)
    (by intros; simp [lie_add,add_lie]) (by intros; simp [lie_smul,smul_lie])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])

include h

theorem regular_move : ∀ᶠ t : k in cofinite, Regular (move G v t z hv) := by
  unfold Regular
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases ij : Pair i j
  · filter_upwards [regular _ (perturb G v i j) (h _ _ ij)] with t ht _
    have left (x : spaces W v t z i) (hx : ∀ y, form _ (move G v t z hv).χ i j x y = 0) : x = 0 := by
      obtain ⟨a,rfl⟩ := (iso W v t z i).surjective x
      have e : a = 0 := by
        apply ht
        intro b
        exact (form_move G v t z hv i j a b).symm.trans (hx _)
      rw [e,map_zero]
    refine ⟨left,fun y hy => left y (fun x => ?_)⟩
    change (move G v t z hv).χ j ⁅(y : L),(x : L)⁆ = 0
    rw [PencilJacobi.symm (k := k)]
    exact hy x
  exact Eventually.of_forall fun _ w => (ij w).elim

noncomputable def slope (ij : Pair i j) (l : I) : End k (W i) :=
  ((form W G.χ i j).toDual (h _ _ ij)).symm.toLinearMap.comp (perturb G v i l)

abbrev Stable (i j : I) := ∀ (t : k) (x y : W i),
  form _ (move G v t z hv).χ i j (iso W v t z i x) (iso W v t z i y) = form W G.χ i j x y

theorem transport (ij : Pair i j) (l : I) (st : Stable G v z hv i j) (t : k)
    (h' : Regular (move G v t z hv)) (x : W i) :
    iso W v t z i ((op (family (table G h) i) j l + t^2 • slope G h v ij l) x) =
      op (family (table (move G v t z hv) h') i) j l (iso W v t z i x) := by
  apply LinearMap.ker_eq_bot.mp (h' _ _ ij).ker_eq_bot
  ext y
  obtain ⟨b,rfl⟩ := (iso W v t z i).surjective y
  have a : form W G.χ i j (slope G h v ij l x) b = G.χ l ⁅⁅v,(x : L)⁆,⁅v,(b : L)⁆⁆ :=
    DFunLike.congr_fun (((form W G.χ i j).toDual (h _ _ ij)).apply_symm_apply (perturb G v i l x)) b
  have f : form W G.χ i j (op (family (table G h) i) j l x) b = form W G.χ i l x b :=
    PencilCoordinates.eval (family (table G h) i) ij l x b
  rw [st,LinearMap.add_apply,LinearMap.smul_apply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,a,f,← form_move G v t z hv i l x b]
  exact (PencilCoordinates.eval (family (table (move G v t z hv) h') i) ij l _ _).symm

omit h [FiniteDimensional k L] in
theorem quad (i r : I) {x : k → L} (cx : Curve k 4 x) : Scalar 4 (fun t => norm G i r (x t)) := by
  let B : LinearMap.BilinForm k L := LinearMap.mk₂ k (fun a b : L => G.χ r ⁅a,b⁆)
    (by intros; simp [add_lie]) (by intros; simp [smul_lie])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])
  exact quadratic cx _ B (PencilSwitch.polar G i r) (by intro a b; rw [PencilSwitch.norm,PencilSwitch.norm,G.scale,map_smul,smul_eq_mul])

omit h [FiniteDimensional k L] in
theorem along {x : k → W i} (cx : Curve k 4 x) (r : I) :
    Scalar 4 (fun t => norm (move G v t z hv) i r (iso W v t z i (x t))) := by
  simp only [norm_move,sq]
  have u := cx.map (W i).subtype
  exact Scalar.add (.inr rfl) (quad G i r u) (((param 4).mul (param 4)).mul
    (quad G i r (u.map (LieAlgebra.ad k L v))))

variable [IsAlgClosed k] (p : Base (table G h))

set_option maxHeartbeats 800000 in
theorem retain (g : PencilLabels.Free i j l) (ir : Pair i r) (st : Stable G v z hv i j)
    (vis : Visible p i r) : ∀ᶠ t : k in cofinite, ∀ (h' : Regular (move G v t z hv))
      (p' : Base (table (move G v t z hv) h')), Visible p' i r := by
  obtain ⟨x,hx⟩ := (test p G.dim g ir).mp vis
  let A := op (family (table G h) i) j l
  let B := slope G h v (first g) l
  have := (table G h).full i ir.1
  obtain ⟨f,hf,unique⟩ := label A B
  have at0 : f 0 = p.β i l / p.β i j := unique 0 _ (by
    rw [zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero]
    exact PencilLabelPath.nil p G.dim g)
  let w (t : k) := ((PencilLabelPath.shift (A + t^2 • B) (f t))^3) x
  have atx : w 0 = (centered p i j l ^ 3) x := by simp [w,at0,centered,A]
  have nz : norm (move G v 0 z hv) i r (iso W v 0 z i (w 0)) ≠ 0 := by
    rw [norm_move,atx,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    exact hx
  have cw : Curve k 4 w := cubic A B x hf 3
  filter_upwards [(along G v z hv cw r).nz (by decide) nz] with t ht h' p'
  let e := iso W v t z i
  let A' := op (family (table (move G v t z hv) h') i) j l
  have u : ∀ x, e ((A + t^2 • B) x) = A' (e x) := transport G h v z hv (first g) l st t h'
  have ft : f t = p'.β i l / p'.β i j := by
    apply unique
    apply LinearMap.ext
    intro y
    apply e.injective
    rw [transfer e _ _ u]
    change (centered p' i j l ^ 4) (e y) = e 0
    rw [PencilLabelPath.nil p' (move G v t z hv).dim g,LinearMap.zero_apply,map_zero]
  apply (test p' (move G v t z hv).dim g ir).mpr
  refine ⟨e x,?_⟩
  have tr : e (w t) = (centered p' i j l ^ 3) (e x) := by
    unfold w
    rw [ft,transfer e _ _ u]
    rfl
  rw [← tr]
  exact ht

include hv in
theorem preserve (hc : c ≠ 0) : ∀ᶠ t : k in cofinite, ∀ (h' : Regular (move G v t z hv))
    (p' : Base (table (move G v t z hv) h')), support p ⊆ support p' := by
  have t : ∀ᶠ t : k in cofinite, ∀ e ∈ support p, ∀ (h' : Regular (move G v t z hv))
      (p' : Base (table (move G v t z hv) h')), e ∈ support p' := by
    apply (eventually_all_finite (Set.toFinite _)).mpr
    rintro ⟨i,r⟩ ⟨ir,vis⟩
    have ex : ∃ j, Pair i j ∧ Stable G v z hv i j := by
      by_cases a : i = c
      · subst i
        exact ⟨r,ir,fun t => center G v t z hv r⟩
      exact ⟨c,⟨ir.1,hc,a⟩,fun t => PencilSwitch.fixed G v t z hv i⟩
    obtain ⟨j,ij,st⟩ := ex
    obtain ⟨l,g⟩ := basis _ _ ij
    filter_upwards [retain G h v z hv p g ir st vis] with t ht h' p'
    exact ⟨ir,ht h' p'⟩
  exact t.mono fun _ a h' p' e he => a e he h' p'

end LieCharTwo.PencilPreserve
