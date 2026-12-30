import LieCharTwo.SpecialVector

namespace LieCharTwo.SpecialShift

open Module FanoDirections PencilTable PencilSwitch PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} (v : W i)

theorem section_exists [IsAlgClosed k] : ∃ f : k →+ k, ∀ x, f x ^ 2 + f x = x := by
  let := ZMod.algebra k 2
  let A := AddMonoidHom.toZModLinearMap 2 ((frobenius k 2).toAddMonoidHom + AddMonoidHom.id k)
  have sur : Function.Surjective A := by
    intro x
    obtain ⟨y,hy⟩ := PencilIsotropic.root (one_ne_zero : (1 : k) ≠ 0) 1 (-x)
    rw [one_mul,one_mul,← sub_eq_add_neg,sub_eq_zero] at hy
    exact ⟨y,hy⟩
  obtain ⟨f,h⟩ := LinearMap.exists_rightInverse_of_surjective A (LinearMap.range_eq_top.mpr sur)
  exact ⟨f.toAddMonoidHom,fun x => LinearMap.congr_fun h x⟩

structure Coeff (G : Grading W) (v : W i) where
  c : I → k
  add : ∀ j l, c (j+l) = c j + c l
  zero : c 0 = 0
  fixed : c i = 0
  eq : ∀ j, c j ^ 2 + c j = G.χ j (G.sqr v)
  nz : ∀ j, 1 + c j ≠ 0

theorem exists_coeff [IsAlgClosed k] : Nonempty (Coeff G v) := by
  obtain ⟨f,h⟩ := section_exists (k := k)
  have t := G.tor _ _ v.property
  refine ⟨fun j => f (G.χ j (G.sqr v)),fun j l => ?_,?_,?_,fun j => h _,fun j => ?_⟩
  · rw [G.add _ t,map_add]
  · have a := G.add _ t 0 0
    rw [zero_add,twice (k := k)] at a
    rw [a,map_zero]
  · rw [show G.χ i (G.sqr v) = 0 from self G v.property,map_zero]
  intro z
  have a : f (G.χ j (G.sqr v)) = 1 := (neg_eq_of_add_eq_zero_right z).symm.trans (PencilTable.minus 1)
  have b := h (G.χ j (G.sqr v))
  rw [a,one_pow,twice (k := k)] at b
  rw [← b,map_zero] at a
  exact zero_ne_one a

variable {G v} (p : Coeff G v)

def a (j : I) := 1 + p.c j

def transform (j : I) : End k L := a p j • LinearMap.id + LieAlgebra.ad k L v

omit [CharP k 2] in
theorem value (j : I) (x : L) : transform p j x = a p j • x + ⁅(v : L),x⁆ := rfl

omit [CharP k 2] in
theorem product (j l : I) : a p j * a p l + G.χ l (G.sqr v) = a p (j+l) * a p l := by
  unfold a
  rw [← p.eq,p.add]
  ring

omit [CharP k 2] in
theorem same (j : I) : a p (i+j) = a p j := by rw [a,a,p.add,p.fixed,zero_add]

omit [CharP k 2] in
theorem square (j : I) : a p j ^ 2 + G.χ j (G.sqr v) = a p j := by
  rw [sq,product,PencilSwitch.cancel,a,p.zero,add_zero,one_mul]

omit [CharP k 2] in
theorem zero (x : L) : transform p 0 x = x + ⁅(v : L),x⁆ := by rw [value,a,p.zero,add_zero,one_smul]

omit [CharP k 2] in
theorem second {x : L} (hx : x ∈ W j) : ⁅(v : L),⁅(v : L),x⁆⁆ = G.χ j (G.sqr v) • x := by
  rw [← G.restricted,G.act _ (G.tor _ _ v.property) _ _ hx]

theorem double {x : L} (hx : x ∈ W j) : transform p j (transform p j x) = a p j • x := by
  rw [value,value,smul_add,lie_add,lie_smul,second hx,add_assoc,← add_assoc (a p j • ⁅(v : L),x⁆),
    twice (k := k),zero_add,smul_smul,← add_smul,← sq,square]

def pair (j : I) (x y : L) : L := a p j ^ 2 • ⁅x,y⁆ + ⁅⁅(v : L),x⁆,⁅(v : L),y⁆⁆

omit [CharP k 2] in
theorem bracket {x y : L} (hx : x ∈ W j) (hy : y ∈ W l) :
    a p (j+l) • ⁅transform p j x,transform p l y⁆ =
      transform p (j+l) ((a p j * a p l) • ⁅x,y⁆ + ⁅⁅(v : L),x⁆,⁅(v : L),y⁆⁆) := by
  have t := product p l j
  rw [add_comm l j,mul_comm (a p l)] at t
  simp only [value,add_lie,lie_add,smul_lie,lie_smul,leibniz_lie (v : L) x y,
    leibniz_lie (v : L) ⁅(v : L),x⁆ ⁅(v : L),y⁆]
  rw [second hx,second hy,smul_lie,lie_smul]
  linear_combination (norm := module) -(product p j l) • ⁅⁅(v : L),x⁆,y⁆ - t • ⁅x,⁅(v : L),y⁆⁆

omit [CharP k 2] in
theorem bracket_same {x y : L} (hx : x ∈ W j) (hy : y ∈ W j) :
    ⁅transform p j x,transform p j y⁆ = transform p 0 (pair p j x y) := by
  simpa only [pair,PencilSwitch.cancel,a,p.zero,add_zero,one_smul,sq] using bracket p hx hy

theorem sqr {x : L} (hx : x ∈ W j) :
    G.sqr (transform p j x) = transform p 0 (a p j ^ 2 • G.sqr x + G.sqr ⁅(v : L),x⁆) := by
  have r (y : L) : ⁅(v : L),G.sqr y⁆ = ⁅y,⁅(v : L),y⁆⁆ := by
    rw [PencilJacobi.symm (k := k) (v : L),G.restricted,PencilJacobi.symm (k := k) y (v : L)]
  rw [value,G.pol,G.scale,smul_lie,zero,lie_add,lie_smul,r,r,second hx,lie_smul,
    PencilJacobi.symm (k := k) ⁅(v : L),x⁆ x,← add_smul,square]

theorem tor {h x : L} (hh : h ∈ W 0) (hx : x ∈ W j) :
    ⁅transform p 0 h,transform p j x⁆ = (G.χ j h + p.c j * G.χ i h) • transform p j x := by
  have t := G.close _ _ _ v.property _ hx
  rw [zero,value,PencilJacobi.symm (k := k) (v : L) h,G.act _ hh _ _ v.property,add_lie,
    lie_add,lie_add,lie_smul,lie_smul,smul_lie,smul_lie,second hx,G.act _ hh _ _ hx,
    G.act _ hh _ _ t,G.add _ hh,← p.eq]
  unfold a
  have ch : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  linear_combination (norm := module) G.χ i h • ch • ⁅(v : L),x⁆

end LieCharTwo.SpecialShift
