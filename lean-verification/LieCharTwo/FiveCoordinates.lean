import LieCharTwo.Transvections

namespace LieCharTwo.FiveCoordinates

open Module FirstPolar Transvections

variable {k E H : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  [AddCommGroup H] [Module k H] (B : LinearMap.BilinForm k E) (nd : B.Nondegenerate)
  (Q : H →ₗ[k] E → k) (stable : ∀ q ∈ LinearMap.range Q, ∀ w r, q ∘ move B w r ∈ LinearMap.range Q)
  {D : LinearMap.BilinForm k E} {h : H} (e : Q h = diag D)
  {x y : E} (nz : pol (Q h) x y ≠ 0)

omit [CharP k 2] in
noncomputable def coordinates (b : Basis (Fin 4) k E) (x y : E) : H →ₗ[k] (Fin 4 → k) × k where
  toFun z := (fun i => Q z (b i),pol (Q z) x y)
  map_add' u v := by ext <;> simp [FirstPolar.add]
  map_smul' c u := by ext <;> simp [FirstPolar.scale]

variable [FiniteDimensional k E] (b : Basis (Fin 4) k E) [IsAlgClosed k]

include nd stable e nz in
theorem prescribe (v : Fin 4 → k) : ∃ t, (∀ i, Q t (b i) = v i) ∧ ∀ u w, pol (Q t) u w = 0 := by
  have n : ∃ a, diag D a ≠ 0 := by
    by_contra! a
    apply nz
    rw [e,pol,a,a,a,sub_zero,sub_zero]
  obtain ⟨a,ha⟩ := n
  choose c g using fun i => IsAlgClosed.exists_pow_nat_eq (v i) (by decide : 0 < 2)
  let f : E →ₗ[k] k := b.constr k c
  let w := (B.toDual nd).symm f
  have eq (z : E) : B w z = f z := DFunLike.congr_fun ((B.toDual nd).apply_symm_apply f) z
  have hD : diag D ∈ LinearMap.range Q := ⟨h,e⟩
  obtain ⟨t,ht⟩ := squares B _ stable hD ha w
  refine ⟨t,fun i => ?_,fun u v => ?_⟩
  · simp only [ht,eq,f,Basis.constr_basis,g]
  rw [ht,pol]
  simp only [map_add,add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,add_zero]
  abel

include nd stable e nz in
theorem onto : Function.Surjective (coordinates Q b x y) := by
  rintro ⟨v,a⟩
  let c := a / pol (Q h) x y
  obtain ⟨t,u,w⟩ := prescribe B nd Q stable e nz b (fun i => v i - c * Q h (b i))
  refine ⟨t + c • h,Prod.ext ?_ ?_⟩
  · funext i
    change Q (t+c • h) (b i) = v i
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,sub_add_cancel]
  change pol (Q (t+c • h)) x y = a
  rw [map_add,map_smul,FirstPolar.add,FirstPolar.scale,w,zero_add,div_mul_cancel₀ _ nz]

variable [FiniteDimensional k H] (bound : finrank k H ≤ 5)

include nd stable e nz bound in
theorem injective : Function.Injective (coordinates Q b x y) := by
  have t := (coordinates Q b x y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto B nd Q stable e nz b),finrank_top,Module.finrank_prod,
    Module.finrank_pi,Fintype.card_fin,finrank_self] at t
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  omega

include nd stable e nz bound in
theorem separate (dim : finrank k E = 4) : Function.Injective Q := by
  let r := finBasisOfFinrankEq k E dim
  intro u v g
  apply injective B nd Q stable e nz r bound
  simp [coordinates,g]

include nd stable e nz bound in
theorem proportional (dim : finrank k E = 4) (s : H) :
    ∃ c : k, ∀ u v, pol (Q s) u v = c * pol (Q h) u v := by
  let r := finBasisOfFinrankEq k E dim
  let c := pol (Q s) x y / pol (Q h) x y
  obtain ⟨t,a,d⟩ := prescribe B nd Q stable e nz r (fun i => Q s (r i) - c * Q h (r i))
  have z : s = t + c • h := by
    apply injective B nd Q stable e nz r bound
    apply Prod.ext
    · funext i
      change Q s (r i) = Q (t+c • h) (r i)
      rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,sub_add_cancel]
    change pol (Q s) x y = pol (Q (t+c • h)) x y
    rw [map_add,map_smul,FirstPolar.add,FirstPolar.scale,d,zero_add,div_mul_cancel₀ _ nz]
  refine ⟨c,fun u v => ?_⟩
  conv => lhs; rw [z,map_add,map_smul,FirstPolar.add,FirstPolar.scale,d,zero_add]

end LieCharTwo.FiveCoordinates
