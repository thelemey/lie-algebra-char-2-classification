import LieCharTwo.CentralRank

namespace LieCharTwo.CentralGenerated

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero PencilGeneric PencilMaximum PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

def Generated (W : I → Submodule k L) := W 0 ≤ Submodule.span k
  {z : L | ∃ (r : I) (x y : W r), ⁅(x : L),(y : L)⁆ = z}

theorem proportional (hi : i ≠ 0) (z : mainOp p i = 0) (x y : W i) :
    ∃ t : k, ∀ r, G.χ r ⁅(x : L),(y : L)⁆ = p.β i r * t := by
  obtain ⟨j,ij⟩ := other i hi
  obtain ⟨l,g⟩ := basis _ _ ij
  let u := ⁅(x : L),(y : L)⁆
  let t := G.χ j u / p.β i j
  have hu := same G x.property y.property
  have a : G.χ i u = p.β i i * t := by rw [p.diag,zero_mul]; exact diag G x.property y.property
  have b : G.χ j u = p.β i j * t := (mul_div_cancel₀ _ (p.nz _ _ ij)).symm
  have c : G.χ l u = p.β i l * t := by
    have e : mainOp p i x = 0 := by rw [z]; rfl
    have m : G.χ l u = p.β i l / p.β i j * G.χ j u := CentralTest.pencil G h p g x y e
    rw [m]
    unfold t
    ring
  have sum (r v) (hr : G.χ r u = p.β i r * t) (hv : G.χ v u = p.β i v * t) :
      G.χ (r+v) u = p.β i (r+v) * t := by rw [G.add _ hu,p.add,add_mul,hr,hv]
  refine ⟨t,fun r => ?_⟩
  rcases PencilZero.span _ _ _ g r with h|h|h|h|h|h|h|h <;> rw [h]
  · simpa only [PencilSwitch.cancel] using sum _ _ a a
  · exact a
  · exact b
  · exact c
  · exact sum _ _ a b
  · exact sum _ _ a c
  · exact sum _ _ b c
  exact sum _ _ a (sum _ _ b c)

omit [IsAlgClosed k] in
theorem relation (g : PencilLabels.Free i j l) (r : I) :
    p.β i j * p.β r l = p.β i l * p.β r j + p.β j l * p.β r i := by
  let P (v : I) := p.β i j * p.β v l = p.β i l * p.β v j + p.β j l * p.β v i
  have a : P i := by unfold P; rw [p.diag,mul_zero,add_zero,mul_comm]
  have b : P j := by unfold P; rw [p.diag,mul_zero,zero_add,p.sym j i,mul_comm]
  have c : P l := by unfold P; rw [p.diag,mul_zero,p.sym l j,p.sym l i,mul_comm (p.β i l),twice (k := k)]
  have sum (r v) (hr : P r) (hv : P v) : P (r+v) := by
    have add x : p.β (r+v) x = p.β r x + p.β v x := by rw [p.sym,p.add,p.sym x r,p.sym x v]
    unfold P at *
    rw [add,add,add,mul_add,mul_add,mul_add,hr,hv,add_add_add_comm]
  rcases PencilZero.span _ _ _ g r with h|h|h|h|h|h|h|h <;> rw [h]
  · have t := sum _ _ a a
    rw [PencilSwitch.cancel] at t
    exact t
  · exact a
  · exact b
  · exact c
  · exact sum _ _ a b
  · exact sum _ _ a c
  · exact sum _ _ b c
  exact sum _ _ a (sum _ _ b c)

theorem start (dim : finrank k (W 0) = 3) (gen : Generated W) :
    ∃ r, r ≠ 0 ∧ mainOp p r ≠ 0 := by
  have g : PencilLabels.Free FanoDirections.a FanoDirections.b FanoDirections.c := by unfold PencilLabels.Free; decide
  generalize FanoDirections.a = i, FanoDirections.b = j, FanoDirections.c = l at g
  by_contra! zero
  let f : L →ₗ[k] k := p.β i j • G.χ l - p.β i l • G.χ j - p.β j l • G.χ i
  have kill : W 0 ≤ LinearMap.ker f := by
    refine le_trans gen (Submodule.span_le.mpr ?_)
    rintro _ ⟨r,x,y,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    by_cases hr : r = 0
    · subst r
      rw [CentralRadical.abelian G x.property y.property,map_zero]
    obtain ⟨t,ht⟩ := proportional G h p hr (zero _ hr) x y
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ht]
    linear_combination t * relation G h p g r
  let A := ((G.χ i).prod (G.χ j)).domRestrict (W 0)
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have a : G.χ i x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have b : G.χ j x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    have c := LinearMap.mem_ker.mp (kill x.property)
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,a,b,mul_zero,sub_zero,smul_eq_mul] at c
    have e := (mul_eq_zero.mp c).resolve_left (p.nz _ _ (first g))
    change x = 0
    exact (Subtype.ext (CentralLocal.sep G g x.property (W 0).zero_mem
      (a.trans (map_zero _).symm) (b.trans (map_zero _).symm) (e.trans (map_zero _).symm)))
  have t := LinearMap.finrank_le_finrank_of_injective inj
  simp [dim] at t

end LieCharTwo.CentralGenerated
