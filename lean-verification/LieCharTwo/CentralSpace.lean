import LieCharTwo.CentralLie

namespace LieCharTwo.CentralSpace

open Module CentralLie PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
variable (S : Submodule k L) (f : L) (t : k)

def eig : Submodule k L where
  carrier := {y | y ∈ S ∧ ⁅f,y⁆ = t • y}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,e⟩ ⟨hb,g⟩
    exact ⟨S.add_mem ha hb,by rw [lie_add,e,g,smul_add]⟩
  smul_mem' := by
    rintro c a ⟨ha,e⟩
    exact ⟨S.smul_mem c ha,by rw [lie_smul,e,smul_comm]⟩

omit [FiniteDimensional k L] [CharP k 2] in
theorem stable {a : L} (ha : Stable S a) (e : ⁅f,a⁆ = 0) : Stable (eig S f t) a := by
  rintro y ⟨hy,h⟩
  exact ⟨ha y hy,by rw [leibniz_lie,e,zero_lie,zero_add,h,lie_smul]⟩

theorem half (hf : Stable S f) (q : ∀ y ∈ S, ⁅f,⁅f,y⁆⁆ = t^2 • y)
    (a : L) (ha : Stable S a) (e : ∀ y ∈ eig S f t, ⁅⁅f,a⁆,y⁆ = y) :
    2 * finrank k (eig S f t) = finrank k S ∧
      ∀ y ∈ eig S f t, ∃ v ∈ S, ⁅f,v⁆ + t • v = y := by
  let P := CentralLie.act S f + t • (LinearMap.id : End k S)
  have p (y : S) : (P y : L) = ⁅f,(y : L)⁆ + t • (y : L) := by
    change (CentralLie.act S f y : L) + t • (y : L) = _
    rw [CentralLie.val S hf]
  have inc : eig S f t ≤ S := fun _ h => h.1
  have ker : LinearMap.ker P = (eig S f t).comap S.subtype := by
    ext y
    rw [LinearMap.mem_ker,← Subtype.val_inj,p,Submodule.coe_zero]
    change _ ↔ y.val ∈ S ∧ ⁅f,y.val⁆ = t • y.val
    rw [add_eq_zero_iff_eq_neg,neg_eq_of_add_eq_zero_right (twice (k := k) _),and_iff_right y.property]
  have sur (y) (hy : y ∈ eig S f t) : ∃ v ∈ S, ⁅f,v⁆ + t • v = y := by
    refine ⟨⁅a,y⁆,ha _ hy.1,?_⟩
    rw [leibniz_lie,e y hy,hy.2,lie_smul,add_assoc,twice (k := k),add_zero]
  have eq : LinearMap.range P = LinearMap.ker P := by
    rw [ker]
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      refine ⟨(P v).property,?_⟩
      change ⁅f,(P v : L)⁆ = t • (P v : L)
      rw [p,lie_add,lie_smul,q _ v.property,smul_add,smul_smul,sq,add_comm]
    intro y hy
    obtain ⟨v,hv,h⟩ := sur y hy
    exact ⟨⟨v,hv⟩,Subtype.ext ((p _).trans h)⟩
  have r := P.finrank_range_add_finrank_ker
  rw [eq,ker,← two_mul] at r
  exact ⟨by rw [← (Submodule.comapSubtypeEquivOfLe inc).finrank_eq]; exact r,sur⟩

theorem outer (hf : Stable S f) (q : ∀ y ∈ S, ⁅f,⁅f,y⁆⁆ = t^2 • y) (nt : t ≠ 0)
    (a : L) (ha : Stable S a) (e : ⁅f,a⁆ = f) :
    2 * finrank k (eig S f t) = finrank k S := by
  have h : Stable S (t⁻¹ • a) := by
    intro y hy
    rw [smul_lie]
    exact S.smul_mem _ (ha _ hy)
  exact (half S f t hf q _ h (fun y hy => by rw [lie_smul,e,smul_lie,hy.2,inv_smul_smul₀ nt])).1

omit [FiniteDimensional k L] [CharP k 2] in
theorem extend {R : Submodule k L} {A B : L →ₗ[k] L}
    (l : ∀ y ∈ S, A y = B y) (r : ∀ y ∈ R, A y = B y) :
    ∀ y ∈ S ⊔ R, A y = B y := by
  intro y hy
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,map_add,l v hv,r w hw]

omit [FiniteDimensional k L] [CharP k 2] in
theorem sum {R T : Submodule k L} {a : L} (l : ∀ y ∈ S, ⁅a,y⁆ ∈ T) (r : ∀ y ∈ R, ⁅a,y⁆ ∈ T) :
    ∀ y ∈ S ⊔ R, ⁅a,y⁆ ∈ T := by
  intro y hy
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  rw [lie_add]
  exact T.add_mem (l _ hv) (r _ hw)

omit [FiniteDimensional k L] [CharP k 2] in
theorem combine {a b : L} (ha : Stable S a) (hb : Stable S b) : Stable S (a + t • b) := by
  intro y hy
  rw [add_lie,smul_lie]
  exact S.add_mem (ha _ hy) (S.smul_mem _ (hb _ hy))

omit [FiniteDimensional k L] in
theorem expand (x h : L) (u : k) (hx : ⁅x,h⁆ = 0) (v : L) :
    ⁅x + u • h,⁅x + u • h,v⁆⁆ = ⁅x,⁅x,v⁆⁆ + u^2 • ⁅h,⁅h,v⁆⁆ := by
  simp only [add_lie,smul_lie,lie_add,lie_smul,smul_add]
  rw [leibniz_lie x h v,hx,zero_lie,zero_add,smul_smul,sq,add_assoc,← add_assoc (u • _),
    twice (k := k),zero_add]

end LieCharTwo.CentralSpace
