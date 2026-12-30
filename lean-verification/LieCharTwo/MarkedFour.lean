import LieCharTwo.MatchForms
import LieCharTwo.TransportEnd
import LieCharTwo.GradedEven

namespace LieCharTwo.MarkedFour

open Module LinearMap FirstPolar TransportEnd SymplecticFour SymplecticSix

variable {k E H : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k E] [FiniteDimensional k H]
  {B : LinearMap.BilinForm k E} {C : LinearMap.BilinForm k H}
  {q : E → k} {r : H → k}

structure Mark (B : LinearMap.BilinForm k E) (q : E → k) : Prop where
  dim : finrank k E = 4
  nd : B.Nondegenerate
  alt : B.IsAlt
  sym : ∀ x y, B x y = B y x
  form : ∃ D : LinearMap.BilinForm k E, q = diag D
  polar : ∃ a : k, a ≠ 0 ∧ ∀ x y, pol q x y = a * B x y

variable (b : Mark B q) (d : Mark C r) (f : SymplecticFour.Frame B) (h : SymplecticFour.Frame C)

omit [CharP k 2] in
include b d f h in
theorem basic : ∃ g : E ≃ₗ[k] H, ∀ x y, C (g x) (g y) = B x y := by
  obtain ⟨v,hv⟩ := SymplecticFour.basis B b.alt b.sym b.dim f
  obtain ⟨w,hw⟩ := SymplecticFour.basis C d.alt d.sym d.dim h
  apply MatchForms.basic B C v w
  intro i j
  rw [hv,hv,hw,hw,← twice j,SymplecticFour.pair B b.alt b.sym f,SymplecticFour.pair C d.alt d.sym h]

include b d in
theorem align [IsAlgClosed k] :
    ∃ (g : E ≃ₗ[k] H) (c : k), c ≠ 0 ∧ (∀ x y, C (g x) (g y) = B x y) ∧
      ∀ x, r (g x) = c^2 * q x := by
  obtain ⟨f⟩ := SymplecticFour.make B b.nd b.alt b.sym b.dim
  obtain ⟨h⟩ := SymplecticFour.make C d.nd d.alt d.sym d.dim
  obtain ⟨g,e⟩ := basic b d f h
  obtain ⟨D,a⟩ := b.form
  obtain ⟨F,u⟩ := d.form
  obtain ⟨s,ns,p⟩ := b.polar
  obtain ⟨t,nt,z⟩ := d.polar
  rw [a] at p
  rw [u] at z
  rw [a,u]
  exact MatchForms.compare B C b.nd b.alt b.sym g e D F s t ns nt p z

variable (g : E ≃ₗ[k] H) (s : ∀ x y, C (g x) (g y) = B x y)

include s b d in
theorem trace {D : End k E} (hd : D ∈ operators B) : tau C h (push g D) = tau B f D := by
  rw [← SymplecticSix.span B b.nd b.dim] at hd
  induction hd using Submodule.span_induction with
  | mem D m =>
    obtain ⟨x,y,rfl⟩ := m
    have e : push g (phi B x y) = phi C (g x) (g y) := TransportEnd.wedge g B C s x y
    rw [e,SymplecticFour.trace B b.alt b.sym b.dim f,SymplecticFour.trace C d.alt d.sym d.dim h,s]
  | zero => simp
  | add x y _ _ u v => rw [map_add,map_add,map_add,u,v]
  | smul a x _ u => rw [map_smul,map_smul,map_smul,u]

omit [CharP k 2] [FiniteDimensional k E] [FiniteDimensional k H] in
theorem matrix (D F : End k E) (a c : k) :
    push g (GradedEven.matrix D F a c) = GradedEven.matrix (push g D) (push g F) a c := by
  simp only [GradedEven.matrix,map_add,map_sub,TransportEnd.mul,map_smul]

end LieCharTwo.MarkedFour
