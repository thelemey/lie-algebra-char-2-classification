import LieCharTwo.TableMatch

namespace LieCharTwo.TableEven

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable SymplecticSix

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  (P : MarkedTable k L)

set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable (j : P.even) {x : L}

noncomputable def lower : L →ₗ[k] k := (P.G.χ P.i).comp (LieAlgebra.ad k L (P.high j))
noncomputable def upper : L →ₗ[k] k := (P.G.χ P.i).comp (LieAlgebra.ad k L (P.low j))
noncomputable def residue : End k L := 1 - (lower P j).smulRight (P.low j)

theorem sub (x : L) : residue P j x = x - lower P j x • P.low j := rfl

theorem unit : lower P j (P.low j) = 1 ∧ upper P j (P.high j) = 1 := by
  change P.G.χ P.i ⁅P.high j,P.low j⁆ = 1 ∧ P.G.χ P.i ⁅P.low j,P.high j⁆ = 1
  rw [TwoCycle.lie (k := k) (P.low j),OddShifts.dual P.G P.p P.h,P.p.data.torus.2.1] <;> exact ⟨rfl,rfl⟩

theorem zero : lower P j (P.high j) = 0 ∧ upper P j (P.low j) = 0 := by
  change P.G.χ P.i ⁅P.high j,P.high j⁆ = 0 ∧ P.G.χ P.i ⁅P.low j,P.low j⁆ = 0
  simp

theorem vanishes (hx : x ∈ P.W j.val) (hy : x ∈ P.mid) : lower P j x = 0 := by
  change P.G.χ P.i ⁅P.high j,x⁆ = 0
  rw [(GradedForm.testY P.G P.p P.q j hx).mp hy,map_zero]

theorem high_line (hx : x ∈ P.W j.val) (hu : x ∈ P.top) : x = upper P j x • P.high j := by
  obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp (WeightBlocks.member P.p.internal hu j.val).1
  have g : x = (b/P.q.c j) • P.high j := by
    change x = (b/P.q.c j) • (P.q.c j • (P.r j.val : L))
    rw [← WeightBlocks.self P.p.internal hx,← e,Submodule.coe_smul_of_tower,
      smul_smul,div_mul_cancel₀ _ (P.q.nz j)]
  rw [g,map_smul,(unit P j).2,smul_eq_mul,mul_one]

theorem middle (hx : x ∈ P.W j.val) : residue P j x ∈ P.mid ∧ residue P j x ∈ P.W j.val := by
  rw [sub]
  have hw := (P.W j.val).sub_mem hx ((P.W j.val).smul_mem (lower P j x) (FirstClass.low_wt P.G P.p P.q j))
  refine ⟨(GradedForm.testY P.G P.p P.q j hw).mpr ?_,hw⟩
  obtain ⟨c,e⟩ := GradedPair.axis P.G P.p P.q j hx
  have h : lower P j x = c := by
    change P.G.χ P.i ⁅P.high j,x⁆ = c
    rw [e,map_smul,P.p.data.torus.2.1,smul_eq_mul,mul_one]
  rw [lie_sub,e,lie_smul,OddShifts.dual P.G P.p P.h,h,sub_self]

noncomputable def matrix : L →ₗ[k] End k P.E where
  toFun x := (TwoCoords.posCoord P.G P.p P.q (j.val+P.i)).comp
    ((LieAlgebra.ad k L (residue P j x)).comp (P.Z P.i))
  map_add' := by intros; apply LinearMap.ext; intro u; simp
  map_smul' := by intros; apply LinearMap.ext; intro u; simp

theorem value (x : L) (u : P.E) : matrix P j x u =
    TwoCoords.posCoord P.G P.p P.q (j.val+P.i) ⁅residue P j x,P.Z P.i u⁆ := rfl

theorem decode (hx : x ∈ P.W j.val) :
    matrix P j x ∈ operators P.form ∧ P.rep j (matrix P j x) (residue P j x) := by
  obtain ⟨a,b⟩ := middle P j hx
  obtain ⟨D,⟨d,r⟩,_⟩ := P.T.full j _ a b
  have e : matrix P j x = D := by
    apply LinearMap.ext
    intro u
    rw [value,r.act,TwoCoords.pos_left]
  rw [e]
  exact ⟨d,r⟩

theorem read {D : End k P.E} (r : P.rep j D x) :
    lower P j x = 0 ∧ matrix P j x = D := by
  have v := vanishes P j r.wt r.inside
  refine ⟨v,LinearMap.ext (fun u => ?_)⟩
  rw [value,sub,v,zero_smul,sub_zero,r.act,TwoCoords.pos_left]

theorem low : matrix P j (P.low j) = 0 := by
  apply LinearMap.ext
  intro u
  rw [value,sub,(unit P j).1,one_smul,sub_self,zero_lie,map_zero,LinearMap.zero_apply]

theorem high : matrix P j (P.high j) = 0 := by
  apply LinearMap.ext
  intro u
  have e : ⁅P.high j,P.Z P.i u⁆ = 0 := OddGlobal.um P.G P.p _ (high_mem P.G P.p P.q j)
    _ (OddAtlas.mem P.G P.p P.q P.i u)
  rw [value,sub,(zero P j).1,zero_smul,sub_zero,e,map_zero,LinearMap.zero_apply]

abbrev Coordinates (P : MarkedTable k L) := k × ↥(operators P.form) × k

omit [CharP k 2] in
theorem triple_dim {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (d : finrank k V = 6) : finrank k (k × V × k) = 8 := by
  rw [Module.finrank_prod,Module.finrank_prod,d,finrank_self]

theorem chart : ∃ U : P.W j.val ≃ₗ[k] Coordinates P, ∀ x : P.W j.val,
    (U x).1 = lower P j x ∧ ((U x).2.1 : End k P.E) = matrix P j x ∧ (U x).2.2 = upper P j x := by
  let W := (P.W j.val).subtype
  let R := ((matrix P j).comp W).codRestrict (operators P.form) (fun x => (decode P j x.property).1)
  let F := ((lower P j).comp W).prod (R.prod ((upper P j).comp W))
  have g : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr ?_
    intro x e
    have a : lower P j x = 0 := congrArg Prod.fst e
    have b : matrix P j x = 0 := congrArg (fun y : Coordinates P => (y.2.1 : End k P.E)) e
    have z : upper P j x = 0 := congrArg (fun y : Coordinates P => y.2.2) e
    have r := (decode P j x.property).2
    rw [sub,a,zero_smul,sub_zero,b] at r
    have h := GradedAlt.faithful P.G P.p P.h P.q j P.p.data.torus.2.1 r.inside r.wt
      (fun u => by rw [r.act,LinearMap.zero_apply,map_zero])
    show x = 0
    apply Subtype.ext
    have t := high_line P j x.property h
    rw [z,zero_smul] at t
    exact t
  have dim : finrank k (P.W j.val) = finrank k (Coordinates P) := by
    have d : finrank k (operators P.form) = 6 := P.T.dim
    change finrank k (P.W j.val) = finrank k (k × ↥(operators P.form) × k)
    rw [P.G.dim _ j.property.1,triple_dim d]
  exact ⟨LinearEquiv.ofBijective F ⟨g,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp g⟩,
    fun _ => ⟨rfl,rfl,rfl⟩⟩

end LieCharTwo.TableEven
