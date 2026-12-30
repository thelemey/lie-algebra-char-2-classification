import LieCharTwo.PlaneNorm

namespace LieCharTwo.CentralTest

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) (p : Base (table G h)) {i j l : I}

/-- Note 208, (2), restricted to one kernel. -/
def Test (i j l : I) := ∀ x : W i, mainOp p i x = 0 →
  (table G h).q i l x = (p.β i l / p.β i j)^2 * (table G h).q i j x

variable [IsAlgClosed k]

theorem pencil (g : PencilLabels.Free i j l) (x y : W i) (hx : mainOp p i x = 0) :
    form W G.χ i l x y = (p.β i l / p.β i j) * form W G.χ i j x y := by
  have t := PencilNormal.read p (first g) l x y
  rw [PencilZero.unique G h p g,hx,map_zero,LinearMap.zero_apply] at t
  have ha := p.nz _ _ (first g)
  change 0 = p.β i j ^ 2 * form W G.χ i l x y + p.β i j * p.β i l * form W G.χ i j x y at t
  have e := (PencilTable.minus _).symm.trans (neg_eq_of_add_eq_zero_right t.symm)
  field_simp
  exact mul_left_cancel₀ ha (by simpa only [sq,mul_assoc,mul_comm,mul_left_comm] using e)

theorem binary (g : PencilLabels.Free i j l) (x y : W i)
    (t : ∀ a : W i, a ∈ ({x,y,x+y} : Set (W i)) → (table G h).q i l a =
      (p.β i l / p.β i j)^2 * (table G h).q i j a)
    (hx : mainOp p i x = 0) : form W G.χ i j x y = 0 := by
  have e := t (x+y) (by simp)
  rw [(table G h).polar _ _ (first (permute _ _ _ g).1), (table G h).polar _ _ (first g),
    t x (by simp),t y (by simp)] at e
  let r := p.β i l / p.β i j
  change r^2 * _ + r^2 * _ + form W G.χ i l x y = r^2 * (_ + _ + form W G.χ i j x y) at e
  have a : r * form W G.χ i j x y = r^2 * form W G.χ i j x y := by
    rw [pencil G h p g x y hx] at e
    unfold r at *
    linear_combination e
  by_contra nz
  have eq := mul_right_cancel₀ nz a
  have nr : r ≠ 0 := div_ne_zero (p.nz _ _ (first (permute _ _ _ g).1)) (p.nz _ _ (first g))
  have one : r = 1 := mul_left_cancel₀ nr (by rw [← sq,← eq,mul_one])
  have z := (div_eq_one_iff_eq (p.nz _ _ (first g))).mp one
  exact (PencilEdges.nonzero p g).2.2.2.1 (by rw [z,PencilElimination.twice (k := k)])

theorem rank (g : PencilLabels.Free i j l)
    (t : ∀ x : W i, mainOp p i x = 0 → x ∉ LinearMap.range (mainOp p i) →
      (table G h).q i l x = (p.β i l / p.β i j)^2 * (table G h).q i j x) :
    finrank k (LinearMap.range (mainOp p i)) = 4 := by
  let N := mainOp p i
  have sq : N^2 = 0 := PencilSmall.zero p G.dim (PencilGeneric.small p G.dim (good G h p)) (first g).1
  have low : finrank k (LinearMap.ker N) ≤ finrank k (LinearMap.range N) := by
    by_contra! e
    obtain ⟨x,hx,y,hy,ne⟩ := PencilPolarization.pair _ (h _ _ (first g)) N e
    have orth (a b : W i) (hb : b ∈ LinearMap.ker N) (ha : a ∈ LinearMap.range N) :
        form W G.χ i j a b = 0 := by
      obtain ⟨w,rfl⟩ := ha
      have ad := (PencilIsotropic.paired p (first g)).adj w b
      rw [axis_eq p g,PencilZero.unique G h p g,show mainOp p i b = 0 from hb,map_zero] at ad
      exact ad
    have ex : x ∉ LinearMap.range N := fun a => ne (orth x y hy a)
    have ey : y ∉ LinearMap.range N := by
      intro a
      exact ne (((family (table G h) i).sym j x y).trans (orth y x hx a))
    have es : x+y ∉ LinearMap.range N := by
      intro a
      have t := orth (x+y) y hy a
      have z : form W G.χ i j y y = 0 := by
        change G.χ j ⁅(y : L),(y : L)⁆ = 0
        rw [lie_self,map_zero]
      rw [map_add,LinearMap.add_apply,z,add_zero] at t
      exact ne t
    apply ne
    apply binary G h p g x y _ hx
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact t _ hx ex
    · exact t _ hy ey
    · exact t _ ((LinearMap.ker N).add_mem hx hy) es
  have inc : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun sq x
  have le := Submodule.finrank_mono inc
  have a := N.finrank_range_add_finrank_ker
  rw [G.dim i (first g).1] at a
  change finrank k (LinearMap.range N) = 4
  omega

theorem image_eq (g : PencilLabels.Free i j l) (t : Test G h p i j l) :
    LinearMap.range (mainOp p i) = LinearMap.ker (mainOp p i) := by
  have r := rank G h p g (fun x hx _ => t x hx)
  have d := (mainOp p i).finrank_range_add_finrank_ker
  rw [G.dim i (first g).1] at d
  apply Submodule.eq_of_le_of_finrank_le _ (by omega)
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun (PencilSmall.zero p G.dim (PencilGeneric.small p G.dim (good G h p)) (first g).1) x

/-- The two relevant coordinates of the square after switching along v. -/
noncomputable def switched (i j : I) (x v : W i) := (table G h).q i j x + (form W G.χ i j x v)^2

theorem choose (ij : Pair i j) (x : W i) (nx : x ≠ 0) : ∃ v, switched G h i j x v = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, form W G.χ i j x y ≠ 0 := by
    by_contra! e
    exact nx ((h _ _ ij).1 x e)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((table G h).q i j x) (by decide : 0 < 2)
  refine ⟨(t / form W G.χ i j x y) • y,?_⟩
  rw [switched,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,ht,PencilElimination.twice (k := k)]

theorem switch_test (g : PencilLabels.Free i j l) (x : W i) (hx : mainOp p i x = 0) (nx : x ≠ 0)
    (central : ∀ v, switched G h i j x v = 0 → switched G h i l x v = 0) :
    (table G h).q i l x = (p.β i l / p.β i j)^2 * (table G h).q i j x := by
  obtain ⟨v,hv⟩ := choose G h (first g) x nx
  have t := central v hv
  rw [switched,pencil G h p g x v hx,mul_pow] at t
  unfold switched at hv
  have a := (PencilTable.minus _).symm.trans (neg_eq_of_add_eq_zero_right hv)
  rwa [← a,← neg_eq_iff_add_eq_zero,PencilTable.minus] at t

theorem rank_of_switch (g : PencilLabels.Free i j l)
    (central : ∀ x : W i, mainOp p i x = 0 → x ∉ LinearMap.range (mainOp p i) →
      ∀ v, switched G h i j x v = 0 → switched G h i l x v = 0) :
    finrank k (LinearMap.range (mainOp p i)) = 4 := by
  apply rank G h p g
  intro x hx ex
  exact switch_test G h p g x hx (fun z => ex (z.symm ▸ (LinearMap.range _).zero_mem)) (central x hx ex)

theorem consequence (tests : ∀ a b c, PencilLabels.Free a b c → Test G h p a b c) (ij : Pair i j) :
    finrank k (LinearMap.range (mainOp p i)) = 4 ∧
    LinearMap.range (mainOp p i) = LinearMap.ker (mainOp p i) ∧
    ∃ a ∈ LinearMap.range (mainOp p i), (table G h).q i j a ≠ 0 := by
  have ranks (u : I) (hu : u ≠ 0) : finrank k (LinearMap.range (mainOp p u)) = 4 := by
    obtain ⟨v,pair⟩ := other _ hu
    obtain ⟨w,g⟩ := basis _ _ pair
    exact rank G h p g (fun x hx _ => tests _ _ _ g x hx)
  obtain ⟨l,g⟩ := basis _ _ ij
  exact ⟨ranks _ ij.1,image_eq G h p g (tests _ _ _ g),PlaneNorm.nonzero G h p ij ranks⟩

end LieCharTwo.CentralTest
