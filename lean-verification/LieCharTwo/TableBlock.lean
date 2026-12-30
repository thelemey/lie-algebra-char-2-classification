import LieCharTwo.TableEven
import LieCharTwo.TableOdd

namespace LieCharTwo.TableBlock

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L R : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R]
  {P : MarkedTable k L} {Q : MarkedTable k R}

open TableEven SymplecticSix TransportEnd

variable (d : TableMatch.Data P Q) (j : P.even)

set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem preserves {D : End k P.E} (h : D ∈ operators P.form) : push d.g D ∈ operators Q.form :=
  TransportEnd.alternates d.g P.form Q.form d.iso D h

noncomputable def links : ↥(operators P.form) →ₗ[k] ↥(operators Q.form) :=
  ((push d.g).comp (operators P.form).subtype).codRestrict _ (fun x => preserves d x.property)

noncomputable def transport : Coordinates P →ₗ[k] Coordinates Q :=
  ((d.c^2)⁻¹ • (1 : End k k)).prodMap ((links d).prodMap (d.c^2 • (1 : End k k)))

theorem invert : Function.Bijective (transport d) := by
  have b : Function.Injective (transport d) := by
    refine (injective_iff_map_eq_zero (transport d)).mpr ?_
    intro x e
    have a : (d.c^2)⁻¹ * x.1 = 0 := congrArg Prod.fst e
    have u : push d.g (x.2.1 : End k P.E) = 0 := congrArg (fun y : Coordinates Q => (y.2.1 : End k Q.E)) e
    have z : d.c^2 * x.2.2 = 0 := congrArg (fun y : Coordinates Q => y.2.2) e
    have t := congrArg (push d.g.symm) u
    rw [TransportEnd.cancel,map_zero] at t
    have n := pow_ne_zero 2 d.nc
    show x = 0
    exact Prod.ext ((mul_eq_zero.mp a).resolve_left (inv_ne_zero n))
      (Prod.ext (Subtype.ext t) ((mul_eq_zero.mp z).resolve_left n))
  have dim : finrank k (Coordinates P) = finrank k (Coordinates Q) := by
    have u : finrank k (operators P.form) = 6 := P.T.dim
    have v : finrank k (operators Q.form) = 6 := Q.T.dim
    change finrank k (k × ↥(operators P.form) × k) = finrank k (k × ↥(operators Q.form) × k)
    simp only [Module.finrank_prod,u,v]
  exact ⟨b,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp b⟩

theorem block : ∃ F : L →ₗ[k] R, (P.W j.val).map F = Q.W (d.σ j.val) ∧
    F (P.low j) = (d.c^2)⁻¹ • Q.low (d.even j) ∧ F (P.high j) = d.c^2 • Q.high (d.even j) ∧
    ∀ D y, P.rep j D y → Q.rep (d.even j) (push d.g D) (F y) := by
  obtain ⟨u,h⟩ := TableEven.chart P j
  obtain ⟨v,g⟩ := TableEven.chart Q (d.even j)
  let e := (u.trans (LinearEquiv.ofBijective (transport d) (invert d))).trans v.symm
  obtain ⟨F,t⟩ := TableOdd.extend e
  have wt (x : L) (hx : x ∈ P.W j.val) : F x ∈ Q.W (d.even j).val := by
    rw [show F x = _ from t ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).property
  have coord (x : L) (hx : x ∈ P.W j.val) :
      lower Q (d.even j) (F x) = (d.c^2)⁻¹ * lower P j x ∧
      matrix Q (d.even j) (F x) = push d.g (matrix P j x) ∧
      upper Q (d.even j) (F x) = d.c^2 * upper P j x := by
    let a : P.W j.val := ⟨x,hx⟩
    have m : v (e a) = transport d (u a) := v.apply_symm_apply _
    rw [show F x = _ from t a]
    obtain ⟨p,q,r⟩ := g (e a)
    rw [← p,← q,← r,m]
    obtain ⟨p₁,q₁,r₁⟩ := h a
    exact ⟨congrArg (fun z => (d.c^2)⁻¹ * z) p₁,congrArg (push d.g) q₁,congrArg (fun z => d.c^2 * z) r₁⟩
  have inj (x : R) (hx : x ∈ Q.W (d.even j).val) (a : lower Q (d.even j) x = 0)
      (b : matrix Q (d.even j) x = 0) (c : upper Q (d.even j) x = 0) : x = 0 := by
    let y : Q.W (d.even j).val := ⟨x,hx⟩
    obtain ⟨p,q,r⟩ := g y
    have t : v y = 0 := Prod.ext (p.trans a) (Prod.ext (Subtype.ext (q.trans b)) (r.trans c))
    exact congrArg Subtype.val (v.injective (t.trans (map_zero v).symm))
  refine ⟨F,TableOdd.maps e t,?_,?_,?_⟩
  · have x := FirstClass.low_wt P.G P.p P.q j
    obtain ⟨a,b,c⟩ := coord _ x
    apply sub_eq_zero.mp
    apply inj _ (Submodule.sub_mem _ (wt _ x) (Submodule.smul_mem _ _ (FirstClass.low_wt Q.G Q.p Q.q (d.even j))))
    · rw [map_sub,map_smul,a,(TableEven.unit P j).1,(TableEven.unit Q (d.even j)).1,smul_eq_mul,sub_self]
    · rw [map_sub,map_smul,b,TableEven.low,TableEven.low,map_zero,smul_zero,sub_self]
    rw [map_sub,map_smul,c,(TableEven.zero P j).2,(TableEven.zero Q (d.even j)).2,mul_zero,smul_zero,sub_self]
  · have x := FirstClass.high_wt P.G P.p P.q j
    obtain ⟨a,b,c⟩ := coord _ x
    apply sub_eq_zero.mp
    apply inj _ (Submodule.sub_mem _ (wt _ x) (Submodule.smul_mem _ _ (FirstClass.high_wt Q.G Q.p Q.q (d.even j))))
    · rw [map_sub,map_smul,a,(TableEven.zero P j).1,(TableEven.zero Q (d.even j)).1,mul_zero,smul_zero,sub_self]
    · rw [map_sub,map_smul,b,TableEven.high,TableEven.high,map_zero,smul_zero,sub_self]
    rw [map_sub,map_smul,c,(TableEven.unit P j).2,(TableEven.unit Q (d.even j)).2,smul_eq_mul,sub_self]
  intro D y hy
  obtain ⟨a,b,_⟩ := coord y hy.wt
  obtain ⟨m,n⟩ := TableEven.read P j hy
  have r := (decode Q (d.even j) (wt y hy.wt)).2
  rwa [TableEven.sub,a,b,m,n,mul_zero,zero_smul,sub_zero] at r

end LieCharTwo.TableBlock
