import LieCharTwo.PencilBeta
import LieCharTwo.PencilPart
import LieCharTwo.PencilTransition

namespace LieCharTwo.PencilNormal

open Module FanoDirections PencilLabels PencilTwist PencilAction PencilCoordinates PencilPropagation
  PencilTable PencilPart PencilTransition

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (T : Table W) {i j l r s : I}

structure Base (T : Table W) where
  β : I → I → k
  add : ∀ i j l, β i (j+l) = β i j + β i l
  sym : ∀ i j, β i j = β j i
  diag : ∀ i, β i i = 0
  nz : ∀ i j, Pair i j → β i j ≠ 0
  label : ∀ i j l, Pair i j → (op (family T i) j l).HasEigenvalue (β i l / β i j)

theorem exists_base [IsAlgClosed k] : Nonempty (Base T) := by
  obtain ⟨β,a,b,c,d,e⟩ := PencilBeta.pairing (system T)
  exact ⟨⟨β,a,b,c,d,e⟩⟩

variable {T} (p : Base T)

noncomputable def N (i j l : I) := normalized (p.β i j) (p.β i l) (op (family T i) j l)

theorem part_eq (ij : Pair i j) (l : I) :
    N p i j l = part T i j l (p.β i l / p.β i j) (p.β i j ^ 2) := by
  have t : p.β i j ^ 2 * (p.β i l / p.β i j) = p.β i j * p.β i l := by
    have g := p.nz _ _ ij
    field_simp
  rw [N,normalized,part,smul_sub,smul_smul,t,sub_eq_add_neg,← neg_smul,minus]

theorem read (ij : Pair i j) (l : I) (x y : W i) :
    (family T i).F j (N p i j l x) y = p.β i j ^ 2 * (family T i).F l x y +
      p.β i j * p.β i l * (family T i).F j x y := by
  simp [N,normalized,eval _ ij]

theorem external (g : PencilLabels.Free i j l) (f : PencilLabels.Free i j s) :
    N p i j l = N p i j s := by
  have ij := first g
  apply LinearMap.ext
  intro x
  apply LinearMap.ker_eq_bot.mp ((family T i).nd _ ij).ker_eq_bot
  ext y
  rw [read p ij,read p ij]
  have t (a b c d : k) : a^2*d+a*b*c = a^2*(c+d)+a*(a+b)*c := by
    have e : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    linear_combination -a^2*c*e
  rcases PencilPlanes.cover _ _ _ g s with eq|eq|eq|eq|eq|eq|eq|eq
  · exact (f.2.2.1 eq).elim
  · exact (f.2.2.2.2.2.1 eq.symm).elim
  · exact (f.2.2.2.2.1 eq.symm).elim
  · rw [eq]
  · exact (f.2.2.2.2.2.2 eq.symm).elim
  · simp [eq,p.add,p.diag,(family T i).add,(family T i).diag]
  · simp only [eq,p.add,(family T i).add]; exact t _ _ _ _
  · simp only [eq,p.add,p.diag,(family T i).add,(family T i).diag,zero_add]; exact t _ _ _ _

theorem neighbor_eq (ij : Pair i j) (l : I) : N p i (i+j) l = N p i j l := by
  have t : op (family T i) (i+j) l = op (family T i) j l := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ker_eq_bot.mp ((family T i).nd _ ij).ker_eq_bot
    ext y
    rw [← neighbor T (show i+j = i+j from rfl),eval _ (PencilTwist.flip (plus ij)),eval _ ij]
  rw [N,N,t,p.add,p.diag,zero_add]

theorem transition (g : PencilLabels.Free i j l) (f : PencilLabels.Free i r s) :
    ∃ u, Jump (N p i j l) (N p i r s) u ∧
      (PencilLabels.Free i j r → u = (p.β i j * p.β i r)⁻¹) := by
  by_cases e : PencilLabels.Free i j r
  · have a := first g
    have b := first f
    rw [external p g e,external p f (permute _ _ _ e).1]
    exact ⟨_,PencilTransition.swap _ _ _ _ (p.nz _ _ a) (p.nz _ _ b)
      (undo _ b a) (undo _ a b),fun _ => rfl⟩
  have disj : r = j ∨ r = i+j := by
    unfold PencilLabels.Free at *
    grind
  have same : N p i j l = N p i r s := by
    rcases disj with rfl|rfl
    · exact external p g f
    rw [neighbor_eq p (first g)]
    apply external p g
    unfold PencilLabels.Free at *
    have zz : ∀ a : I, a+a = 0 := by decide
    have h : i+(i+j) = j := by rw [← add_assoc,zz,zero_add]
    grind
  refine ⟨0,?_,fun b => (e b).elim⟩
  rw [same]
  constructor <;> simp

theorem independent (g : PencilLabels.Free i j l) (f : PencilLabels.Free i r s) (n : ℕ) :
    LinearMap.ker ((N p i j l)^n) = LinearMap.ker ((N p i r s)^n) ∧
    LinearMap.range ((N p i j l)^n) = LinearMap.range ((N p i r s)^n) := by
  obtain ⟨_,h,_⟩ := transition p g f
  exact powers h n

theorem fixed [IsAlgClosed k] (g : PencilLabels.Free i j l) (f : PencilLabels.Free i r s)
    (dim : finrank k (W i) = 8) : (N p i r s)^2 = (N p i j l)^2 ∧
      (N p i r s)^3 = (N p i j l)^3 := by
  obtain ⟨_,h,_⟩ := transition p g f
  apply stable h
  rw [part_eq p (first g)]
  exact (eight T g dim (p.label _ _ _ (first g)) _).1

/-- The normalized nilpotent parts satisfy the derivation rule on a plane. -/
theorem rule (g : PencilLabels.Free i j l) (x : W i) (y : W j) :
    N p (i+j) i l (PencilTable.mul T (first g) rfl x y) =
      PencilTable.mul T (first g) rfl (N p i j l x) y +
      PencilTable.mul T (first g) rfl x (N p j i l y) := by
  obtain ⟨m⟩ := (system T).act _ _ _ g
  have eq (v : W i) (w : W j) : PencilTable.mul T (first g) rfl v w = m.xy.mul v w :=
    Subtype.ext (m.bracket v w).symm
  have a : p.β (i+j) i = p.β i j := by rw [p.sym,p.add,p.diag,zero_add]
  have b : p.β (i+j) l = p.β i l + p.β j l := by rw [p.sym,p.add,p.sym l i,p.sym l j]
  simp only [eq,N,normalized,a,b,p.sym j i,LinearMap.add_apply,LinearMap.smul_apply,
    one_apply_eq_self,m.xy.rule,map_add,map_smul]
  module

theorem square_rule (g : PencilLabels.Free i j l) (x : W i) (y : W j) :
    ((N p (i+j) i l)^2) (PencilTable.mul T (first g) rfl x y) =
      PencilTable.mul T (first g) rfl (((N p i j l)^2) x) y +
      PencilTable.mul T (first g) rfl x (((N p j i l)^2) y) := by
  simp only [sq,mul_apply_eq_comp,rule p g,map_add]
  rw [add_assoc]
  have t (v : W (i+j)) : v + v = 0 := by
    rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]
  rw [← add_assoc (PencilTable.mul T _ _ _ (N p j i l y)),t,zero_add]

end LieCharTwo.PencilNormal
