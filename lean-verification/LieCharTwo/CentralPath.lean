import LieCharTwo.CentralRank

namespace LieCharTwo.CentralPath

open Module Filter PencilOpen PencilLabelPath PencilPreserve FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l r c : I}

def Seen (i j : I) := ∃ x : W i, (table G h).q i j (mainOp p i x) ≠ 0

def pairs := {e : I × I | Pair e.1 e.2 ∧ Seen G h p e.1 e.2}

theorem criterion (g : PencilLabels.Free i j l) (ir : Pair i r) :
    Seen G h p i r ↔ ∃ x, (table G h).q i r ((centered p i j l ^ 1) x) ≠ 0 := by
  have t := (PencilZero.unique G h p g).symm.trans (normalize p (first g) l)
  unfold Seen
  rw [t]
  simp only [pow_one,LinearMap.smul_apply,hom _ ir,ne_eq,mul_eq_zero,
    pow_ne_zero 2 (pow_ne_zero 2 (p.nz _ _ (first g))),false_or]

variable (v : L) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0) (hv : v ∈ W c)

set_option maxHeartbeats 800000 in
theorem retain (g : PencilLabels.Free i j l) (ir : Pair i r) (st : Stable G v z hv i j)
    (vis : Seen G h p i r) : ∀ᶠ t : k in cofinite, ∀ (h' : Regular (move G v t z hv))
      (p' : Base (table (move G v t z hv) h')), Seen _ h' p' i r := by
  obtain ⟨x,hx⟩ := (criterion G h p g ir).mp vis
  let A := op (family (table G h) i) j l
  let B := slope G h v (first g) l
  have := (table G h).full i ir.1
  obtain ⟨f,hf,unique⟩ := label A B
  have at0 : f 0 = p.β i l / p.β i j := unique 0 _ (by
    rw [zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero]
    exact PencilLabelPath.nil p G.dim g)
  let w (t : k) := ((PencilLabelPath.shift (A + t^2 • B) (f t))^1) x
  have atx : w 0 = (centered p i j l ^ 1) x := by simp [w,at0,centered,A]
  have nz : norm (move G v 0 z hv) i r (iso W v 0 z i (w 0)) ≠ 0 := by
    rw [norm_move,atx,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    exact hx
  have cw : Curve k 4 w := cubic A B x hf 1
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
  apply (criterion _ h' p' g ir).mpr
  refine ⟨e x,?_⟩
  have tr : e (w t) = (centered p' i j l ^ 1) (e x) := by
    unfold w
    rw [ft,transfer e _ _ u]
    rfl
  rw [← tr]
  exact ht

include hv in
theorem preserve (hc : c ≠ 0) : ∀ᶠ t : k in cofinite, ∀ (h' : Regular (move G v t z hv))
    (p' : Base (table (move G v t z hv) h')), pairs G h p ⊆ pairs _ h' p' := by
  have t : ∀ᶠ t : k in cofinite, ∀ e ∈ pairs G h p, ∀ (h' : Regular (move G v t z hv))
      (p' : Base (table (move G v t z hv) h')), e ∈ pairs _ h' p' := by
    apply (eventually_all_finite (Set.toFinite _)).mpr
    rintro ⟨i,r⟩ ⟨ir,vis⟩
    have ex : ∃ j, Pair i j ∧ Stable G v z hv i j := by
      by_cases a : i = c
      · subst i
        exact ⟨r,ir,fun t => center G v t z hv r⟩
      exact ⟨c,⟨ir.1,hc,a⟩,fun t => PencilSwitch.fixed G v t z hv i⟩
    obtain ⟨j,ij,st⟩ := ex
    obtain ⟨l,g⟩ := basis _ _ ij
    filter_upwards [retain G h p v z hv g ir st vis] with t ht h' p'
    exact ⟨ir,ht h' p'⟩
  exact t.mono fun _ a h' p' e he => a e he h' p'

theorem transfer_center (g : PencilLabels.Free i j l) (v : W i) (t : k)
    (z : ∀ x : L, ⁅(v : L),⁅(v : L),x⁆⁆ = 0) (h' : Regular (move G v t z v.property))
    (p' : Base (table (move G v t z v.property) h')) (x : W i) :
    iso W v t z i ((centered p i j l ^ 1) x) = (centered p' i j l ^ 1) (iso W v t z i x) := by
  let e := iso W v t z i
  let U := move G v t z v.property
  let A := op (family (table G h) i) j l
  let B := op (family (table U h') i) j l
  have tr (a) : e (A a) = B (e a) := by
    apply LinearMap.ker_eq_bot.mp (h' _ _ (first g)).ker_eq_bot
    ext y
    obtain ⟨b,rfl⟩ := e.surjective y
    have u : form W G.χ i j (A a) b = form W G.χ i l a b :=
      PencilCoordinates.eval (family (table G h) i) (first g) l a b
    rw [center G v t z v.property j,u,← center G v t z v.property l]
    exact (PencilCoordinates.eval (family (table U h') i) (first g) l _ _).symm
  have := (table G h).full i (first g).1
  obtain ⟨f,_,uniq⟩ := label A 0
  simp only [smul_zero,add_zero] at uniq
  have a := uniq 0 _ (PencilLabelPath.nil p G.dim g)
  have b : f 0 = p'.β i l / p'.β i j := by
    apply uniq
    apply LinearMap.ext
    intro w
    apply e.injective
    rw [transfer _ _ _ tr]
    change (centered p' i j l ^ 4) (e w) = e 0
    rw [PencilLabelPath.nil p' U.dim g,LinearMap.zero_apply,map_zero]
  unfold centered
  rw [a.symm.trans b]
  exact transfer _ _ _ tr _ _ _

include s in
theorem direction (g : PencilLabels.Free i j l) (nz : mainOp p i ≠ 0) (miss : ¬Seen G h p i j) :
    ∃ (y v : W i), form W G.χ i j v (mainOp p i y) ≠ 0 ∧
      (table G h).q i j v = 0 ∧ (table G h).q i l v = 0 := by
  let D := mainOp p i
  let F := form W G.χ i j
  let q := PencilIsotropic.q p i j l
  have ij := first g
  have e := (axis_eq p g).trans (PencilZero.unique G h p g)
  have ad := (PencilIsotropic.paired p ij).adj
  have alt := (PencilIsotropic.paired p ij).alt
  have alt' := (PencilIsotropic.paired p ij).next
  have pol (a b) : q (a+b) = q a + q b + F (D a) b := by
    have t := PencilIsotropic.polar p g a b
    rw [e] at t
    exact t
  rw [e] at ad alt'
  obtain ⟨x,y,hxy⟩ : ∃ x y, F (D x) y ≠ 0 := by
    by_contra! h'
    exact nz (LinearMap.ext fun x => (h _ _ ij).1 _ (h' x))
  obtain ⟨z,y,zw,hz⟩ : ∃ z y, F z (D y) ≠ 0 ∧ q z = 0 := by
    by_cases qy : q y = 0
    · exact ⟨y,x,fun he => hxy (((family (table G h) i).sym j _ _).trans he),qy⟩
    obtain ⟨t,ht⟩ := PencilIsotropic.root qy (F (D x) y) (q x)
    refine ⟨x + t • y,y,?_,?_⟩
    · change F (D x) y ≠ 0 at hxy
      have a : F y (D y) = 0 := ((family (table G h) i).sym j _ _).trans (alt' y)
      rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,a,smul_zero,add_zero]
      exact fun he => hxy ((ad x y).trans he)
    rw [pol,map_smul,smul_eq_mul,show q (t • y) = t^2 * q y from PencilIsotropic.scale p g t y]
    linear_combination ht
  let w := D y
  have kw : mainOp p i w = 0 := by
    have t := note207 G h p g
    rw [PencilZero.unique G h p g] at t
    exact DFunLike.congr_fun t y
  have a : (table G h).q i j w = 0 := by by_contra he; exact miss ⟨y,he⟩
  have b := CentralRank.test G h p s g nz w kw
  rw [a,mul_zero] at b
  let c := (table G h).q i j z / F z w
  let v := z + c • w
  have f : F v w ≠ 0 := by
    unfold v
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,show F w w = 0 from alt _,smul_zero,add_zero]
    exact zw
  have t : (table G h).q i j v = 0 := by
    unfold v
    rw [(table G h).polar _ _ ij,hom _ ij,a,mul_zero,add_zero,map_smul,smul_eq_mul]
    change (table G h).q i j z + (table G h).q i j z / F z w * F z w = 0
    rw [div_mul_cancel₀ _ zw,twice (k := k)]
  refine ⟨y,v,f,t,?_⟩
  have u : q w = 0 := by unfold q PencilIsotropic.q; rw [a,b,mul_zero,mul_zero,add_zero]
  have r : q v = 0 := by
    unfold v
    have aux : F (D z) w = 0 := (ad z w).trans (by rw [kw,map_zero])
    rw [pol,hz,show q (c • w) = c^2 * q w from PencilIsotropic.scale p g c w,u,
      map_smul,aux,smul_zero,mul_zero,zero_add,zero_add]
  unfold q PencilIsotropic.q at r
  rw [t,mul_zero,add_zero] at r
  exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ (p.nz _ _ ij))

include s in
theorem gain (ij : Pair i j) (nz : mainOp p i ≠ 0) (miss : ¬Seen G h p i j) :
    ∃ (V : I → Submodule k L) (U : Grading V) (r : Regular U) (b : Base (table U r)),
      U.sqr = G.sqr ∧ DirectSum.IsInternal V ∧ pairs G h p ⊆ pairs U r b ∧ Seen U r b i j := by
  obtain ⟨l,g⟩ := basis i j ij
  obtain ⟨y,v,nv,a,b⟩ := direction G h p s g nz miss
  have z := PencilZero.null G g v a b
  obtain ⟨t,⟨h',pres⟩,nt⟩ := (((regular_move G h v z v.property).and
    (preserve G h p v z v.property ij.1)).and (eventually_cofinite_ne 0)).exists
  let U := move G v t z v.property
  obtain ⟨p'⟩ := exists_base (table U h')
  refine ⟨_,U,h',p',rfl,CentralRank.internal s v t z,pres h' p',?_⟩
  let w := mainOp p i y
  have qw : PencilSwitch.norm G i j w = 0 := by
    by_contra e
    exact miss ⟨y,e⟩
  have nw : (table U h').q i j (iso W v t z i w) ≠ 0 := by
    change PencilSwitch.norm (move G v t z v.property) i j (iso W v t z i w) ≠ 0
    rw [norm_move,qw,zero_add,PencilSwitch.norm,tor_square G (same G v.property w.property) ij.2.1]
    exact mul_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ nv)
  have e : w = p.β i j ^ 2 • (centered p i j l ^ 1) y := by
    unfold w
    rw [← PencilZero.unique G h p g,normalize p ij,LinearMap.smul_apply,pow_one]
  rw [e,map_smul,hom _ ij,transfer_center G h p g v t z h' p'] at nw
  exact (criterion U h' p' g ij).mpr ⟨_,right_ne_zero_of_mul nw⟩

end LieCharTwo.CentralPath
