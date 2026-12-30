import LieCharTwo.PencilPreserve

namespace LieCharTwo.PencilZero

open Module Filter FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilGeneric PencilMaximum PencilLabelPath PencilLocal PencilRange PencilPreserve

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) {i j l : I}

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
theorem span : ∀ i j l : I, PencilLabels.Free i j l → ∀ r : I, r = 0 ∨ r = i ∨ r = j ∨
    r = l ∨ r = i+j ∨ r = i+l ∨ r = j+l ∨ r = i+(j+l) := by
  unfold PencilLabels.Free
  decide +kernel

omit [FiniteDimensional k L] in
theorem null (g : PencilLabels.Free i j l) (v : W i) (a : PencilSwitch.norm G i j v = 0)
    (b : PencilSwitch.norm G i l v = 0) : ∀ x : L, ⁅(v : L),⁅(v : L),x⁆⁆ = 0 := by
  have t := G.tor _ _ v.property
  have z : G.sqr v = 0 := by
    apply G.sep _ t
    intro r
    have e : G.χ i (G.sqr v) = 0 := self G v.property
    unfold PencilSwitch.norm at a b
    have u := G.add _ t 0 0
    rw [zero_add,PencilElimination.twice (k := k)] at u
    rcases span _ _ _ g r with h|h|h|h|h|h|h|h <;> rw [h] <;> simp only [G.add _ t,e,a,b,u,add_zero]
  intro x
  rw [← G.restricted,z,zero_lie]

variable [IsAlgClosed k] (p : Base (table G h))

theorem transfer_center (g : PencilLabels.Free i j l) (v : W i) (t : k)
    (z : ∀ x : L, ⁅(v : L),⁅(v : L),x⁆⁆ = 0) (h' : Regular (move G v t z v.property))
    (p' : Base (table (move G v t z v.property) h')) (x : W i) :
    iso W v t z i ((centered p i j l ^ 3) x) = (centered p' i j l ^ 3) (iso W v t z i x) := by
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

def Admissible {W : I → Submodule k L} (T : Table W) : Prop :=
  ∃ (G : Grading W) (h : Regular G), T = table G h

set_option maxHeartbeats 800000 in
theorem gain (ij : Pair i j) (large : 4 ≤ finrank k (R p i)) (miss : ¬ Visible p i j) :
    ∃ (V : I → Submodule k L) (U : Table V) (b : Base U), Admissible U ∧
      support p ⊆ support b ∧ Visible b i j := by
  obtain ⟨l,g⟩ := basis i j ij
  obtain ⟨r,v,nv,a,b⟩ := PencilIsotropic.direction p G.dim g large miss
  have z := null G g v a b
  obtain ⟨t,⟨h',pres⟩,nt⟩ := (((regular_move G h v z v.property).and
    (preserve G h v z v.property p ij.1)).and (eventually_cofinite_ne 0)).exists
  let U := move G v t z v.property
  obtain ⟨p'⟩ := exists_base (table U h')
  refine ⟨_,_,p',⟨U,h',rfl⟩,pres h' p',?_⟩
  obtain ⟨x,rfl⟩ := onto p r
  let w := (der p i (proj p i x)).val
  have qw : PencilSwitch.norm G i j w = 0 := by
    by_contra e
    exact miss ⟨proj p i x,e⟩
  have nw : (table U h').q i j (iso W v t z i w) ≠ 0 := by
    change PencilSwitch.norm (move G v t z v.property) i j (iso W v t z i w) ≠ 0
    rw [norm_move,qw,zero_add,PencilSwitch.norm,tor_square G (same G v.property w.property) ij.2.1]
    exact mul_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ nv)
  have e : w = (p.β i j ^ 2)^3 • (centered p i j l ^ 3) x := by
    change (mainOp p i * M p i) x = _
    rw [← (powers p G.dim ij).2,axis_eq p g,normalize p ij,smul_pow,LinearMap.smul_apply]
  rw [e,map_smul,hom _ ij,transfer_center G h p g v t z h' p'] at nw
  exact (test p' U.dim g ij).mpr ⟨_,right_ne_zero_of_mul nw⟩

theorem good : Good p := by
  apply maximize p Admissible ⟨G,h,rfl⟩
  · rintro V U ⟨F,u,rfl⟩
    exact F.dim
  · rintro V U b ⟨F,u,rfl⟩ i j
    exact gain F u b

/-- Note 207, with no genericity, rank or nonvanishing assumptions on the nilpotent part. -/
theorem note207 (g : PencilLabels.Free i j l) : (N p i j l)^2 = 0 :=
  square_zero p G.dim (good G h p) g

theorem unique (g : PencilLabels.Free i j l) : N p i j l = mainOp p i :=
  PencilGeneric.independent p G.dim (good G h p) g

end LieCharTwo.PencilZero
