import LieCharTwo.PencilPropagation

namespace LieCharTwo.PencilTable

open Module FanoDirections PencilLabels PencilTwist PencilAction PencilCoordinates PencilPropagation

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {W : I → Submodule k L} {i j r l : I}

/-- The characters need only be evaluated on brackets in a single weight. -/
def form (W : I → Submodule k L) (χ : I → L →ₗ[k] k) (i j : I) : LinearMap.BilinForm k (W i) :=
  LinearMap.mk₂ k (fun x y => χ j ⁅(x : L),(y : L)⁆)
    (by intros; simp [add_lie]) (by intros; simp [smul_lie])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])

/-- Input to 206 in coordinates. q i j x is the value of j on the square of x.
No condition on spectra, choices of eigenvectors or dimensions of the weights. -/
structure Table (W : I → Submodule k L) where
  full : ∀ i, i ≠ 0 → Nontrivial (W i)
  close : ∀ i j, Pair i j → ∀ x : W i, ∀ y : W j, ⁅(x : L),(y : L)⁆ ∈ W (i+j)
  χ : I → L →ₗ[k] k
  add : ∀ i a b x y, form W χ i (a+b) x y = form W χ i a x y + form W χ i b x y
  diag : ∀ i x y, form W χ i i x y = 0
  nd : ∀ i j, Pair i j → (form W χ i j).Nondegenerate
  q : ∀ i, I → W i → k
  polar : ∀ i j, Pair i j → ∀ x y, q i j (x+y) = q i j x + q i j y + form W χ i j x y
  square : ∀ i j, Pair i j → ∀ x : W i, ∀ y : W j,
    ⁅(x : L),⁅(x : L),(y : L)⁆⁆ = q i j x • (y : L)

variable (T : Table W)

theorem minus (x : k) : -x = x := by
  apply neg_eq_of_add_eq_zero_right
  rw [← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]

noncomputable def family : Forms k W := fun i =>
  ⟨form W T.χ i,T.add i,T.diag i,by
    intro a x y
    change T.χ a ⁅(x : L),(y : L)⁆ = T.χ a ⁅(y : L),(x : L)⁆
    rw [← lie_skew,map_neg,minus],T.nd i⟩

def mul (ij : Pair i j) (eq : i+j = r) : W i →ₗ[k] W j →ₗ[k] W r :=
  LinearMap.mk₂ k (fun x y => ⟨⁅(x : L),(y : L)⁆,eq ▸ T.close _ _ ij x y⟩)
    (by intros; ext; simp [add_lie]) (by intros; ext; simp [smul_lie])
    (by intros; ext; simp [lie_add]) (by intros; ext; simp [lie_smul])

set_option synthInstance.maxSize 2048 in
theorem line (ij : Pair i j) (eq : i+j = r) :
    Pair j r ∧ Pair r i ∧ j+r = i ∧ r+i = j ∧ i+r = j := by
  subst r
  exact (show ∀ x y : I, Pair x y → Pair y (x+y) ∧ Pair (x+y) x ∧
    y+(x+y) = x ∧ x+y+x = y ∧ x+(x+y) = y by unfold Pair; decide) _ _ ij

theorem neighbor (eq : i+j = r) (x y : W i) :
    (family T i).F r x y = (family T i).F j x y := by
  rw [← eq,(family T i).add,(family T i).diag,zero_add]

theorem jacobi (ij : Pair i j) (jr : Pair j r) (ri : Pair r i)
    (e : i+j = r) (f : j+r = i) (g : r+i = j) (l : I) (x : W i) (y : W j) (z : W r) :
    (family T r).F l (mul T ij e x y) z =
      (family T i).F l x (mul T jr f y z) + (family T j).F l y (mul T ri g z x) := by
  change T.χ l ⁅⁅(x : L),(y : L)⁆,(z : L)⁆ = T.χ l ⁅(x : L),⁅(y : L),(z : L)⁆⁆ +
    T.χ l ⁅(y : L),⁅(z : L),(x : L)⁆⁆
  rw [lie_lie,map_sub,sub_eq_add_neg,minus,← lie_skew (z : L) (x : L),lie_neg,map_neg,minus]

def Represents (j l : I) (A : End k (W i)) : Prop :=
  ∀ x y, (family T i).F j (A x) y = (family T i).F l x y

/-- Jacobi determines the derivation rule for any choice of neighbor coordinates. -/
theorem mixed (ij : Pair i j) (e : i+j = r) {A : End k (W i)} {B : End k (W j)} {D : End k (W r)}
    (a : Represents T j l A) (b : Represents T r l B) (d : Represents T i l D) :
    ∃ m : Mixed A B D, ∀ x y, (m.mul x y : L) = ⁅(x : L),(y : L)⁆ := by
  obtain ⟨jr,ri,f,g,h⟩ := line ij e
  let P : Pencil A := ⟨(family T i).F j,(family T i).nd _ ij,by
    intro x y
    rw [a,(family T i).sym j x,a,(family T i).sym l],T.q i j,T.polar _ _ ij⟩
  refine ⟨⟨P,mul T ij e,mul T (flip ri) h,?_,?_⟩,fun _ _ => rfl⟩
  · intro x y
    exact Subtype.ext (T.square _ _ ij x y)
  intro x y
  apply LinearMap.ker_eq_bot.mp ((family T r).nd _ ri).ker_eq_bot
  ext z
  have one := jacobi T ij jr ri e f g j (A x) y z
  rw [neighbor T g,(family T j).diag,add_zero,a] at one
  have two := jacobi T ij jr ri e f g i x (B y) z
  rw [(family T i).diag,zero_add,neighbor T f,b] at two
  rw [d,map_add,LinearMap.add_apply,one,two]
  exact jacobi T ij jr ri e f g l x y z

variable [FiniteDimensional k L]

theorem system : System (family T) := by
  refine ⟨T.full,?_⟩
  intro i j l h
  have ij := first h
  obtain ⟨jr,ri,f,g,_⟩ := line ij rfl
  have a : Represents T j l (op (family T i) j l) := eval _ ij _
  have b : Represents T (i+j) l (op (family T j) i l) := by
    intro x y
    rw [neighbor T (add_comm j i),eval _ (flip ij)]
  have d : Represents T i l (op (family T (i+j)) i l) := eval _ ri _
  obtain ⟨m,hm⟩ := mixed T ij rfl a b d
  obtain ⟨n,_⟩ := mixed T jr f b d a
  obtain ⟨p,_⟩ := mixed T ri g d a b
  exact ⟨⟨m,n,p,hm⟩⟩

/-- The theorem of note 206 for a weight table with polarized squares. -/
theorem note206 [IsAlgClosed k] (h : PencilLabels.Free i j l) :
    ∃! t, (op (family T i) j l).HasEigenvalue t := PencilPropagation.unique (system T) h

/-- The nilpotent part on the entire weight, including the defective case. -/
theorem nilpotent [IsAlgClosed k] (h : PencilLabels.Free i j l) {t : k}
    (ht : (op (family T i) j l).HasEigenvalue t) : IsNilpotent (op (family T i) j l - t • 1) := by
  let A := op (family T i) j l
  have sub : (⨆ s, A.maxGenEigenspace s) ≤ A.maxGenEigenspace t := by
    refine iSup_le fun s x hx => ?_
    by_cases z : x = 0
    · rw [z]; exact Submodule.zero_mem _
    obtain ⟨m,_,hm⟩ := End.mem_genEigenspace.mp hx
    have hs : A.HasEigenvalue s := End.hasEigenvalue_of_hasGenEigenvalue (k := m)
      ((Submodule.ne_bot_iff _).mpr ⟨x,End.mem_genEigenspace_nat.mpr hm,z⟩)
    rwa [← (note206 T h).unique hs ht]
  rw [End.iSup_maxGenEigenspace_eq_top] at sub
  apply End.isNilpotent_iff_of_finite.mpr
  intro x
  obtain ⟨n,_,hn⟩ := End.mem_genEigenspace.mp (sub (x := x) trivial)
  exact ⟨n,hn⟩

end LieCharTwo.PencilTable
