import LieCharTwo.PencilNormal

namespace LieCharTwo.PencilVolume

open Module FanoDirections PencilLabels PencilTwist PencilAction PencilCoordinates PencilPropagation
  PencilTable PencilPart PencilNormal

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {T : Table W} (p : Base T) {i j l r s v : I}

/-- Coordinates of a toral element on the binary characters. -/
def AdditiveCoordinates (t : I → k) : Prop := ∀ i j, t (i+j) = t i + t j

def volume (i j l : I) (t : I → k) := p.β j l * t i + p.β i l * t j + p.β i j * t l

variable {t : I → k}

theorem swap_left (i j l : I) : volume p i j l t = volume p j i l t := by
  rw [volume,volume,p.sym i j,add_comm (p.β j l * t i)]

theorem swap_right (i j l : I) : volume p i j l t = volume p i l j t := by
  rw [volume,volume,p.sym j l,add_right_comm]

theorem along (ht : AdditiveCoordinates t) (i j l s : I) :
    volume p i j (l+s) t = volume p i j l t + volume p i j s t := by
  unfold AdditiveCoordinates at ht
  simp only [volume,p.add,ht,add_mul,mul_add]; abel

theorem repeat_left (i j : I) : volume p i j i t = 0 := by
  rw [volume,p.diag,zero_mul,add_zero,p.sym j i,CharTwo.add_self_eq_zero]

theorem outside (ht : AdditiveCoordinates t) (g : PencilLabels.Free i j l) (f : PencilLabels.Free i j s) :
    volume p i j l t = volume p i j s t := by
  have z : volume p i j j t = 0 := by rw [swap_left,repeat_left]
  rcases PencilPlanes.cover _ _ _ g s with eq|eq|eq|eq|eq|eq|eq|eq
  · exact (f.2.2.1 eq).elim
  · exact (f.2.2.2.2.2.1 eq.symm).elim
  · exact (f.2.2.2.2.1 eq.symm).elim
  · rw [eq]
  · exact (f.2.2.2.2.2.2 eq.symm).elim
  · rw [eq,along p ht,repeat_left,zero_add]
  · rw [eq,along p ht,z,zero_add]
  · rw [eq,along p ht,along p ht,repeat_left,z,zero_add,zero_add]

theorem through (ht : AdditiveCoordinates t) (g : PencilLabels.Free i j l) (f : PencilLabels.Free i r s) :
    volume p i j l t = volume p i r s t := by
  by_cases e : PencilLabels.Free i j r
  · rw [outside p ht g e,outside p ht f (permute _ _ _ e).1,swap_right]
  have disj : r = j ∨ r = i+j := by unfold PencilLabels.Free at *; grind
  rcases disj with rfl|rfl
  · exact outside p ht g f
  have h : PencilLabels.Free i j s := by
    have zz : ∀ a : I, a+a = 0 := by decide
    have h : i+(i+j) = j := by rw [← add_assoc,zz,zero_add]
    unfold PencilLabels.Free at *
    grind
  rw [outside p ht g h,swap_right p i j s,swap_right p i (i+j) s,along p ht,repeat_left,zero_add]

/-- A single linear functional δ, independent of the chosen binary basis. -/
theorem invariant (ht : AdditiveCoordinates t) (g : PencilLabels.Free i j l) (f : PencilLabels.Free v r s) :
    volume p i j l t = volume p v r s t := by
  by_cases e : i = v
  · subst v; exact through p ht g f
  obtain ⟨x,b⟩ := PencilPropagation.basis i v ⟨g.1,f.1,e⟩
  rw [through p ht g b,through p ht f (permute _ _ _ b).2.1,swap_left]

def delta (t : I → k) := volume p a b c t

theorem coordinates (ht : AdditiveCoordinates t) (g : PencilLabels.Free i j l) :
    delta p t = volume p i j l t :=
  invariant p ht (show PencilLabels.Free a b c by unfold PencilLabels.Free; decide) g

theorem vanishes (i : I) : delta p (p.β i) = 0 := by
  by_cases z : i = 0
  · have zero (r : I) : p.β 0 r = 0 := by rw [p.sym]; simpa using p.add r 0 0
    simp [z,delta,volume,zero]
  obtain ⟨j,hj,ne⟩ := (show ∀ x : I, ∃ y, y ≠ 0 ∧ x ≠ y by decide) i
  obtain ⟨l,g⟩ := PencilPropagation.basis i j ⟨z,hj,ne⟩
  rw [coordinates p (p.add i) g,volume,p.diag,mul_zero,zero_add,mul_comm,CharTwo.add_self_eq_zero]

def Z (i j : I) (r : I) : k := if r = 0 ∨ r = i ∨ r = j ∨ r = i+j then 0 else (p.β i j)⁻¹

theorem outside_value (g : PencilLabels.Free i j l) : Z p i j l = (p.β i j)⁻¹ := by
  rw [Z,ite_eq_right]
  unfold PencilLabels.Free at g
  grind

theorem split (ht : AdditiveCoordinates t) (hi : t i = 0) (ij : Pair i j) (r : I) :
    t r = (t j / p.β i j) * p.β i r + delta p t * Z p i j r := by
  have nz := p.nz _ _ ij
  by_cases g : PencilLabels.Free i j r
  · rw [coordinates p ht g,volume,hi,mul_zero,zero_add,outside_value p g]
    have e : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    field_simp
    linear_combination -t j * p.β i r * e
  have disj : r = 0 ∨ r = i ∨ r = j ∨ r = i+j := by
    unfold PencilLabels.Free at g
    unfold Pair at ij
    grind
  rw [Z,ite_eq_left disj,mul_zero,add_zero]
  have t0 : t 0 = 0 := by simpa using ht 0 0
  have h0 : p.β i 0 = 0 := by simpa using p.add i 0 0
  rcases disj with rfl|rfl|rfl|rfl
  · rw [t0,h0,mul_zero]
  · rw [hi,p.diag,mul_zero]
  · rw [div_mul_cancel₀ _ nz]
  · rw [ht,hi,zero_add,p.add,p.diag,zero_add,div_mul_cancel₀ _ nz]

/-- Formula (2) as equality of all torus coordinates. -/
theorem bracket (ij : Pair i j) (x y : W i) :
    (fun r => T.χ r ⁅(x : L),(y : L)⁆) =
      (T.χ j ⁅(x : L),(y : L)⁆ / p.β i j) • p.β i +
      delta p (fun r => T.χ r ⁅(x : L),(y : L)⁆) • Z p i j := by
  funext r
  exact split p (t := fun v => T.χ v ⁅(x : L),(y : L)⁆) (fun u v => T.add _ u v x y)
    (T.diag _ x y) ij r

theorem polar (g : PencilLabels.Free i j l) (x y : W i) :
    (family T i).F j (N p i j l x) y / p.β i j = delta p (fun r => T.χ r ⁅(x : L),(y : L)⁆) := by
  have nz := p.nz _ _ (first g)
  rw [read p (first g),coordinates p (fun u v => T.add i u v x y) g,volume]
  change _ = p.β j l * (family T i).F i x y + p.β i l * (family T i).F j x y + p.β i j * (family T i).F l x y
  rw [(family T i).diag,mul_zero,zero_add]
  field_simp
  ring

def onPlane (i j r : I) := r = 0 ∨ r = i ∨ r = j ∨ r = i+j

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
theorem binary : ∀ i j x y : I, Pair i j →
    (onPlane i j (x+y) ↔ (onPlane i j x ↔ onPlane i j y)) := by
  unfold Pair onPlane
  decide +kernel

theorem additive_Z (ij : Pair i j) : AdditiveCoordinates (Z p i j) := by
  intro x y
  have h := binary _ _ x y ij
  unfold onPlane at h
  by_cases a : onPlane i j x <;> by_cases b : onPlane i j y <;>
    unfold onPlane at a b <;> simp [Z,h,a,b,CharTwo.add_self_eq_zero]

theorem unit_Z (g : PencilLabels.Free i j l) : delta p (Z p i j) = 1 := by
  rw [coordinates p (additive_Z p (first g)) g,volume,outside_value p g]
  simp [Z,p.nz _ _ (first g)]

theorem change_Z (g : PencilLabels.Free i j l) :
    Z p i j = (p.β i j * p.β i l)⁻¹ • p.β i + Z p i l := by
  funext r
  have e := split p (additive_Z p (first g)) (i := i) (by simp [Z])
    (first (permute _ _ _ g).1) r
  rw [outside_value p g,unit_Z p g,one_mul,div_eq_mul_inv,← mul_inv] at e
  exact e

/-- The common plane is precisely the span of the two indicated directions. -/
theorem plane (ij : Pair i j) (ht : AdditiveCoordinates t) :
    delta p t = 0 ↔ ∃ x y : k, t = x • p.β i + y • p.β j := by
  obtain ⟨l,g⟩ := PencilPropagation.basis _ _ ij
  have nz := p.nz _ _ ij
  constructor
  · intro h
    rw [coordinates p ht g,volume] at h
    refine ⟨t j / p.β i j,t i / p.β i j,PencilPlanes.extend g _ _ ht ?_ ?_ ?_ ?_⟩
    · intros; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,p.add,mul_add]; abel
    · simp [p.diag,p.sym j i,nz]
    · simp [p.diag,nz]
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      rw [← sub_eq_zero,sub_eq_add_neg,minus]
      linear_combination h
  · rintro ⟨x,y,rfl⟩
    have e := vanishes p i
    have f := vanishes p j
    simp only [delta,volume,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e f ⊢
    linear_combination x*e + y*f

theorem independent (ij : Pair i j) (x y : k) (h : x • p.β i + y • p.β j = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · simpa [p.diag,p.nz _ _ ij] using congrFun h j
  · simpa [p.diag,p.nz _ _ (PencilTwist.flip ij)] using congrFun h i

end LieCharTwo.PencilVolume
