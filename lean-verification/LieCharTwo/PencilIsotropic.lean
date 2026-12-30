import LieCharTwo.PencilMaximum

namespace LieCharTwo.PencilIsotropic

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilLocal PencilRange PencilGeneric PencilMaximum PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l : I}

open Polynomial in
omit [CharP k 2] in
theorem root [IsAlgClosed k] {a : k} (ha : a ≠ 0) (b c : k) : ∃ t, a*t^2 + b*t + c = 0 := by
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root (C a * X^2 + C b * X + C c) (by
    intro h
    have e := natDegree_eq_of_degree_eq_some h
    rw [natDegree_quadratic ha] at e
    contradiction)
  exact ⟨t,by simpa [IsRoot] using h⟩

variable [IsAlgClosed k] (d : ∀ a, a ≠ 0 → finrank k (W a) = 8)
include d

omit [IsAlgClosed k] d in
theorem paired (ij : Pair i j) : PencilChains.Paired ((family T i).F j) (axis p i j) := by
  obtain ⟨l,g⟩ := basis _ _ ij
  rw [axis_eq p g,part_eq p ij]
  exact PencilPart.paired T g _ _

theorem last (ij : Pair i j) (large : 4 ≤ finrank k (R p i)) :
    ∃ x y : W i, (family T i).F j ((axis p i j ^ 3) x) y ≠ 0 := by
  by_contra! h
  apply cube p d ij.1 large
  rw [pow_succ',show mainOp p i ^ 2 = M p i from rfl,← (powers p d ij).2]
  exact LinearMap.ext fun x => ((family T i).nd _ ij).1 _ (h x)

theorem singular (ij : Pair i j) (il : Pair i l) (large : 4 ≤ finrank k (R p i)) :
    ∃ r : R p i, (der p i r).val ≠ 0 ∧ T.q i l (der p i r).val = 0 := by
  obtain ⟨x,y,h⟩ := last p d ij large
  rw [(powers p d ij).2] at h
  let r := proj p i x
  let s := proj p i y
  let F := (family T i).F j
  have xy : F (der p i r).val y ≠ 0 := h
  have yx : F (der p i s).val x ≠ 0 := by
    change F ((mainOp p i * M p i) y) x ≠ 0
    rw [← (powers p d ij).2] at h ⊢
    have a := (paired p ij).adj
    unfold F
    rw [show (3:ℕ) = 1+1+1 from rfl,pow_succ',sq,mul_apply_eq_comp,mul_apply_eq_comp,a,a,a,
      (family T i).sym]
    exact h
  have xx : F (der p i r).val x = 0 := by
    change F ((mainOp p i * M p i) x) x = 0
    rw [← (powers p d ij).2]
    exact PencilChains.alternating (paired p ij) 3 x
  by_cases z : T.q i l (der p i r).val = 0
  · exact ⟨r,fun e => xy (by rw [e,map_zero,LinearMap.zero_apply]),z⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.q i l (der p i s).val / T.q i l (der p i r).val) (by decide : 0 < 2)
  refine ⟨s+t • r,?_,?_⟩
  · intro e
    have h' := congrArg (fun w => F w x) e
    simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,LinearMap.add_apply,
      LinearMap.smul_apply,xx,smul_zero,add_zero,map_zero,LinearMap.zero_apply] at h'
    exact yx h'
  · have u : form W T.χ i l (der p i s).val (t • (der p i r).val) = 0 :=
      PencilOmega.isotropic p d il _ (t • der p i r)
    rw [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,T.polar _ _ il,u,
      hom T il,ht,div_mul_cancel₀ _ z,twice (k := k),add_zero]

def q (i j l : I) (x : W i) := p.β i j ^ 2 * T.q i l x + p.β i j * p.β i l * T.q i j x

omit [IsAlgClosed k] d in
theorem polar (g : PencilLabels.Free i j l) (x y : W i) :
    q p i j l (x+y) = q p i j l x + q p i j l y + (family T i).F j (axis p i j x) y := by
  rw [axis_eq p g,PencilNormal.read p (first g)]
  unfold q
  rw [T.polar _ _ (first g),T.polar _ _ (first (permute _ _ _ g).1)]
  change _ = _ + (p.β i j ^ 2 * form W T.χ i l x y + p.β i j * p.β i l * form W T.χ i j x y)
  ring

omit [IsAlgClosed k] d in
theorem scale (g : PencilLabels.Free i j l) (c : k) (x : W i) :
    q p i j l (c • x) = c^2 * q p i j l x := by
  unfold q
  rw [hom T (first g),hom T (first (permute _ _ _ g).1)]
  ring

theorem witness (g : PencilLabels.Free i j l) (large : 4 ≤ finrank k (R p i)) :
    ∃ x, q p i j l (axis p i j x) ≠ 0 := by
  obtain ⟨x,y,h⟩ := last p d (first g) large
  by_contra! e
  have t := polar p g (axis p i j x) (axis p i j y)
  rw [← map_add,e,e,e,zero_add,zero_add,← (paired p (first g)).adj] at t
  exact h t.symm

theorem direction (g : PencilLabels.Free i j l) (large : 4 ≤ finrank k (R p i))
    (miss : ¬ Visible p i j) : ∃ (r : R p i) (v : W i),
      (family T i).F j v (der p i r).val ≠ 0 ∧ T.q i j v = 0 ∧ T.q i l v = 0 := by
  have ij := first g
  have il := first (permute _ _ _ g).1
  obtain ⟨r,nr,hr⟩ := singular p d ij il large
  have jr : T.q i j (der p i r).val = 0 := by by_contra h; exact miss ⟨r,h⟩
  let w := (der p i r).val
  let F := (family T i).F j
  have nw : axis p i j w = 0 := by
    rw [agree p d ij _ (kernel p d ij.1 (der p i r))]
    exact congrArg Subtype.val (sqD p d ij.1 r)
  obtain ⟨x,hx⟩ : ∃ x, F x w ≠ 0 := by
    by_contra! h
    exact nr (((family T i).nd _ ij).2 _ h)
  obtain ⟨y,hy⟩ := witness p d g large
  obtain ⟨t,ht⟩ := root hy (F (axis p i j x) (axis p i j y)) (q p i j l x)
  let z := x + t • axis p i j y
  have hz : q p i j l z = 0 := by
    unfold z
    rw [polar p g,scale p g,map_smul,smul_eq_mul]
    unfold F at ht
    linear_combination ht
  have zw : F z w ≠ 0 := by
    unfold z F
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,(paired p ij).adj,nw,map_zero,
      smul_zero,add_zero]
    exact hx
  let c := T.q i j z / F z w
  let v := z + c • w
  have f : F v w ≠ 0 := by
    unfold v F
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,(paired p ij).alt,smul_zero,add_zero]
    exact zw
  have a : T.q i j v = 0 := by
    have e : T.q i j w = 0 := jr
    unfold v
    rw [T.polar _ _ ij,hom T ij,e,mul_zero,add_zero,map_smul,smul_eq_mul]
    change T.q i j z + T.q i j z / F z w * F z w = 0
    rw [div_mul_cancel₀ _ zw,twice (k := k)]
  refine ⟨r,v,f,a,?_⟩
  have u : q p i j l w = 0 := by unfold q w; rw [hr,jr,mul_zero,mul_zero,add_zero]
  have b : q p i j l v = 0 := by
    unfold v
    rw [polar p g,hz,scale p g,u,map_smul,(paired p ij).adj,nw,map_zero,smul_zero,mul_zero,add_zero,add_zero]
  unfold q at b
  rw [a,mul_zero,add_zero] at b
  exact (mul_eq_zero.mp b).resolve_left (pow_ne_zero _ (p.nz _ _ ij))

end LieCharTwo.PencilIsotropic
