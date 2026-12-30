import LieCharTwo.Note208

namespace LieCharTwo.SpecialVector

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

omit [FiniteDimensional k L] in
theorem root {V : Type*} [AddCommGroup V] [Module k V] (q : V → k)
    (add : ∀ a b, q (a+b) = q a + q b) (scale : ∀ t : k, ∀ a, q (t • a) = t^2 * q a) :
    ∃ f : V →ₗ[k] k, ∀ a, (f a)^2 = q a := by
  choose f hf using fun a => IsAlgClosed.exists_pow_nat_eq (q a) (by decide : 0 < 2)
  have inj (a b : k) (e : a^2 = b^2) : a = b :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun e => e.trans (PencilTable.minus b))
  refine ⟨⟨⟨f,?_⟩,?_⟩,hf⟩
  · intro a b
    apply inj
    rw [hf,add,add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_mul,add_zero,hf,hf]
  intro t a
  change f (t • a) = t * f a
  apply inj
  rw [hf,scale,mul_pow,hf]

variable (res : Note208.Result G h p)

include res in
theorem abelian (ij : Pair i j) (x y : W i) (hx : mainOp p i x = 0) (hy : mainOp p i y = 0) :
    ⁅(x : L),(y : L)⁆ = 0 := by
  obtain ⟨l,g⟩ := basis _ _ ij
  obtain ⟨_,eq,_,H,_,_,_,_,a⟩ := res _ _ _ g
  obtain ⟨z,rfl⟩ : x ∈ LinearMap.range (mainOp p i) := eq.symm ▸ (LinearMap.mem_ker.mpr hx)
  have e := (PencilIsotropic.paired p ij).adj z y
  rw [axis_eq p g,PencilZero.unique G h p g,hy,map_zero] at e
  rw [(a _ hx).1 y,show form W G.χ i j (mainOp p i z) y = 0 from e,zero_smul]

include res in
theorem choose (ij : Pair i j) :
    ∃ (v : W i) (f : LinearMap.ker (mainOp p i) →ₗ[k] k), f ≠ 0 ∧
      ∀ x : LinearMap.ker (mainOp p i), form W G.χ i j x.val v = f x ∧
        (table G h).q i j x.val = (f x)^2 ∧ G.sqr ((x.val : L) + ⁅(v : L),(x.val : L)⁆) = 0 := by
  obtain ⟨l,g⟩ := basis _ _ ij
  obtain ⟨_,eq,⟨w,hw,nw⟩,H,ht,a,_,_,row⟩ := res _ _ _ g
  let R := LinearMap.ker (mainOp p i)
  let q (x : R) := (table G h).q i j x.val
  have add (x y : R) : q (x+y) = q x + q y := by
    change G.χ j (G.sqr ((x.val : L) + (y.val : L))) = _
    rw [G.pol,abelian G h p res ij _ _ x.property y.property,add_zero,map_add]
    rfl
  obtain ⟨f,hf⟩ := root q add (fun t x => hom _ ij t x.val)
  obtain ⟨b,hb⟩ := LinearMap.exists_extend f
  let e := (form W G.χ i j).toDual (h _ _ ij)
  let v := e.symm b
  refine ⟨v,f,?_,?_⟩
  · intro z
    let y : R := ⟨w,by rw [eq] at hw; exact hw⟩
    have t := hf y
    rw [z,LinearMap.zero_apply,zero_pow (by decide : 2 ≠ 0)] at t
    exact nw t.symm
  intro x
  have b1 : form W G.χ i j x.val v = f x := by
    have c := (family (table G h) i).sym j x.val v
    exact c.trans ((DFunLike.congr_fun (e.apply_symm_apply b) x.val).trans (LinearMap.congr_fun hb x))
  refine ⟨b1,(hf x).symm,?_⟩
  have r := row x.val x.property
  have t : ⁅(v : L),(x.val : L)⁆ = f x • H := by
    rw [PencilJacobi.symm (k := k),r.1,b1]
  have z : ⁅(x.val : L),H⁆ = 0 := by
    rw [PencilJacobi.symm (k := k),G.act _ ht _ _ x.val.property,a,zero_smul]
  rw [t,G.pol,r.2,G.scale,lie_smul,z,smul_zero,add_zero,hf]
  exact twice (k := k) _

omit [FiniteDimensional k L] [IsAlgClosed k] in
include G in
theorem same_bracket (v a b : W i) :
    ⁅(a : L) + ⁅(v : L),(a : L)⁆,(b : L) + ⁅(v : L),(b : L)⁆⁆ = ⁅(a : L),(b : L)⁆ := by
  rw [add_lie,lie_add,lie_add,CentralRadical.abelian G (same G v.property a.property) (same G v.property b.property),
    G.act _ (same G v.property a.property) _ _ b.property,diag G v.property a.property,zero_smul,
    PencilJacobi.symm (k := k) (a : L) ⁅(v : L),(b : L)⁆,G.act _ (same G v.property b.property) _ _ a.property,
    diag G v.property b.property,zero_smul,add_zero,add_zero,add_zero]

end LieCharTwo.SpecialVector
