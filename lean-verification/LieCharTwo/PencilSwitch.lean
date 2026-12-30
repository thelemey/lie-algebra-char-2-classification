import LieCharTwo.PencilIsotropic

namespace LieCharTwo.PencilSwitch

open Module FanoDirections PencilTable PencilTwist PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {W : I → Submodule k L} {i j c : I} {x y : L}

/-- Homogeneous data for a restricted algebra. W 0 is the torus. -/
structure Grading (W : I → Submodule k L) where
  χ : I → L →ₗ[k] k
  sqr : L → L
  pol : ∀ x y : L, sqr (x+y) = sqr x + sqr y + ⁅x,y⁆
  scale : ∀ a : k, ∀ x, sqr (a • x) = a^2 • sqr x
  restricted : ∀ x y : L, ⁅sqr x,y⁆ = ⁅x,⁅x,y⁆⁆
  dim : ∀ i, i ≠ 0 → finrank k (W i) = 8
  close : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, ⁅x,y⁆ ∈ W (i+j)
  tor : ∀ i, ∀ x ∈ W i, sqr x ∈ W 0
  add : ∀ x ∈ W 0, ∀ i j, χ (i+j) x = χ i x + χ j x
  sep : ∀ x ∈ W 0, (∀ i, χ i x = 0) → x = 0
  act : ∀ h ∈ W 0, ∀ i, ∀ x ∈ W i, ⁅h,x⁆ = χ i h • x

variable (G : Grading W)

def Regular : Prop := ∀ i j, Pair i j → (form W G.χ i j).Nondegenerate

def norm (_i j : I) (x : L) := G.χ j (G.sqr x)

omit [CharP k 2] in
theorem self (hx : x ∈ W i) : norm G i i x = 0 := by
  by_cases z : x = 0
  · have e := G.scale 0 (0 : L)
    simp at e
    simp [norm,z,e]
  have t := G.act _ (G.tor _ _ hx) _ _ hx
  rw [G.restricted,lie_self,lie_zero] at t
  exact (smul_eq_zero.mp t.symm).resolve_right z

omit [CharP k 2] in
theorem polar (i j : I) (x y : L) : norm G i j (x+y) =
    norm G i j x + norm G i j y + G.χ j ⁅x,y⁆ := by simp only [norm,G.pol,map_add]

omit [CharP k 2] in
theorem diag (hx : x ∈ W i) (hy : y ∈ W i) : G.χ i ⁅x,y⁆ = 0 := by
  have t := polar G i i x y
  rw [self G hx,self G hy,self G ((W i).add_mem hx hy),zero_add,zero_add] at t
  exact t.symm

theorem cancel : ∀ i : I, i+i = 0 := by decide

include G in
omit [CharP k 2] in
theorem same (hx : x ∈ W i) (hy : y ∈ W i) : ⁅x,y⁆ ∈ W 0 := by
  simpa only [cancel] using G.close i i _ hx _ hy

noncomputable def table [FiniteDimensional k L] (h : Regular G) : Table W where
  full i hi := Module.finrank_pos_iff.mp (by rw [G.dim i hi]; decide : 0 < finrank k (W i))
  close i j _ x y := G.close i j _ x.property _ y.property
  χ := G.χ
  add _ a b x y := G.add _ (same G x.property y.property) a b
  diag _ x y := diag G x.property y.property
  nd := h
  q i j x := norm G i j x
  polar i j _ x y := polar G i j x y
  square i j _ x y := (G.restricted _ _).symm.trans (G.act _ (G.tor _ _ x.property) _ _ y.property)

variable (v : L) (t : k) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0)

noncomputable def slide (v : L) (t : k) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0) : L ≃ₗ[k] L := by
  let f : L →ₗ[k] L := LinearMap.id + t • LieAlgebra.ad k L v
  have h : Function.Involutive f := by
    intro x
    change x + t • ⁅v,x⁆ + t • ⁅v,x + t • ⁅v,x⁆⁆ = x
    rw [lie_add,lie_smul,z,smul_zero,add_zero,add_assoc,twice (k := k),add_zero]
  exact ⟨f,f,h,h⟩

include z

theorem apply_slide (x : L) : slide v t z x = x + t • ⁅v,x⁆ := rfl

theorem bracket (x y : L) :
    ⁅slide v t z x,slide v t z y⁆ = slide v t z (⁅x,y⁆ + t^2 • ⁅⁅v,x⁆,⁅v,y⁆⁆) := by
  simp only [apply_slide,add_lie,lie_add,smul_lie,lie_smul,leibniz_lie v x y,
    leibniz_lie v ⁅v,x⁆ ⁅v,y⁆,z,zero_lie,lie_zero,add_zero,smul_zero,smul_add]
  module

theorem square (x : L) :
    G.sqr (slide v t z x) = slide v t z (G.sqr x + t^2 • G.sqr ⁅v,x⁆) := by
  have h (a : L) : ⁅v,G.sqr a⁆ = ⁅a,⁅v,a⁆⁆ := by
    rw [PencilJacobi.symm (k := k) v,G.restricted,PencilJacobi.symm (k := k) a v]
  rw [apply_slide,G.pol,G.scale,lie_smul,apply_slide,lie_add,lie_smul,h,h,z,lie_zero,
      smul_zero,add_zero,add_assoc]

omit z [CharP k 2] in
include G in
theorem shifted (hv : v ∈ W c) (hx : x ∈ W i) (hy : y ∈ W j) :
    ⁅⁅v,x⁆,⁅v,y⁆⁆ ∈ W (i+j) := by
  have h := G.close _ _ _ (G.close _ _ _ hv _ hx) _ (G.close _ _ _ hv _ hy)
  rwa [add_add_add_comm,cancel,zero_add] at h

noncomputable def spaces (W : I → Submodule k L) (v : L) (t : k) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0)
    (i : I) := (W i).map (slide v t z).toLinearMap

noncomputable def iso (W : I → Submodule k L) (v : L) (t : k) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0)
    (i : I) : W i ≃ₗ[k] spaces W v t z i := (slide v t z).submoduleMap (W i)

noncomputable def coord (i : I) := (G.χ i).comp (slide v t z).symm.toLinearMap

theorem coord_val (i : I) (x : L) : coord G v t z i (slide v t z x) = G.χ i x :=
  congrArg (G.χ i) ((slide v t z).symm_apply_apply x)

noncomputable def move (v : L) (t : k) (z : ∀ a : L, ⁅v,⁅v,a⁆⁆ = 0) (hv : v ∈ W c) : Grading (spaces W v t z) where
  χ := coord G v t z
  sqr := G.sqr
  pol := G.pol
  scale := G.scale
  restricted := G.restricted
  dim i hi := (iso W v t z i).finrank_eq.symm.trans (G.dim i hi)
  close := by
    rintro i j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,(W _).add_mem (G.close _ _ _ hx _ hy)
      ((W _).smul_mem (t^2) (shifted G v hv hx hy)),(bracket v t z x y).symm⟩
  tor := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨_,(W _).add_mem (G.tor _ _ hx) ((W _).smul_mem (t^2)
      (G.tor _ _ (G.close _ _ _ hv _ hx))),(square G v t z x).symm⟩
  add := by
    rintro _ ⟨x,hx,rfl⟩ i j
    simp only [LinearEquiv.coe_toLinearMap,coord_val,G.add _ hx]
  sep := by
    rintro _ ⟨x,hx,rfl⟩ h
    have e := G.sep x hx (fun i => (coord_val G v t z i x).symm.trans (h i))
    rw [e,map_zero]
  act := by
    rintro _ ⟨h,hh,rfl⟩ i _ ⟨x,hx,rfl⟩
    simp only [LinearEquiv.coe_toLinearMap,bracket,coord_val,G.act _ hh i x hx,
      PencilJacobi.symm (k := k) v h,G.act _ hh c v hv,smul_lie,z,smul_zero,add_zero,map_smul]

theorem form_move (hv : v ∈ W c) (i j : I) (x y : W i) :
    form _ (move G v t z hv).χ i j (iso W v t z i x) (iso W v t z i y) =
      form W G.χ i j x y + t^2 * G.χ j ⁅⁅v,(x : L)⁆,⁅v,(y : L)⁆⁆ := by
  change coord G v t z j ⁅slide v t z x,slide v t z y⁆ = _
  rw [bracket,coord_val,map_add,map_smul,smul_eq_mul]
  rfl

theorem norm_move (hv : v ∈ W c) (i j : I) (x : W i) :
    norm (move G v t z hv) i j (iso W v t z i x) = norm G i j x + t^2 * norm G i j ⁅v,(x : L)⁆ := by
  change coord G v t z j (G.sqr (slide v t z x)) = _
  rw [square,coord_val,map_add,map_smul,smul_eq_mul]
  rfl

theorem fixed (hv : v ∈ W c) (i : I) (x y : W i) :
    form _ (move G v t z hv).χ i c (iso W v t z i x) (iso W v t z i y) = form W G.χ i c x y := by
  have h := G.close _ _ _ x.property _ (G.close _ _ _ hv _ y.property)
  rw [add_left_comm,cancel,add_zero] at h
  have a := diag G hv h
  rw [leibniz_lie,z,lie_zero,add_zero] at a
  rw [form_move,a,mul_zero,add_zero]

theorem center (hv : v ∈ W c) (j : I) (x y : W c) :
    form _ (move G v t z hv).χ c j (iso W v t z c x) (iso W v t z c y) = form W G.χ c j x y := by
  have h := same G hv x.property
  have e := G.act _ h 0 _ (same G hv y.property)
  have a := G.add _ h 0 0
  rw [zero_add,twice (k := k)] at a
  rw [form_move,e,a,zero_smul,map_zero,mul_zero,add_zero]

omit z [CharP k 2] in
theorem tor_square [FiniteDimensional k L] (hh : x ∈ W 0) (hj : j ≠ 0) : G.χ j (G.sqr x) = G.χ j x ^ 2 := by
  have : Nontrivial (W j) := Module.finrank_pos_iff.mp (by rw [G.dim j hj]; decide : 0 < finrank k (W j))
  obtain ⟨y,hy⟩ := exists_ne (0 : W j)
  apply smul_left_injective k (show (y : L) ≠ 0 from fun e => hy (Subtype.ext e))
  change G.χ j (G.sqr x) • (y : L) = G.χ j x ^ 2 • (y : L)
  rw [← G.act _ (G.tor _ _ hh) _ _ y.property,G.restricted,G.act _ hh _ _ y.property,lie_smul,
    G.act _ hh _ _ y.property,sq,mul_smul]

end LieCharTwo.PencilSwitch
