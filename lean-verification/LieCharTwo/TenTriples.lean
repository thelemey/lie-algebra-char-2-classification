import Mathlib

namespace LieCharTwo.TenTriples
open Module LinearMap
variable {k : Type*} [Field k] [CharP k 2]

abbrev V (k : Type*) := Fin 6 → k
abbrev Coeff (k : Type*) := Fin 15 → k

def row : Fin 15 → Fin 6 := ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def col : Fin 15 → Fin 6 := ![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]

def value (d : Coeff k) (x y : V k) : k :=
  ∑ i, d i * (x (row i) * y (col i) + x (col i) * y (row i))

omit [CharP k 2] in
def form (d : Coeff k) : LinearMap.BilinForm k (V k) :=
  LinearMap.mk₂ k (value d)
    (by intro x y z; unfold value; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; simp only [Pi.add_apply]; ring)
    (by intro a x z; unfold value; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)
    (by intro x y z; unfold value; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; simp only [Pi.add_apply]; ring)
    (by intro a x z; unfold value; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)

theorem alt (d : Coeff k) : (form d).IsAlt := by
  intro x
  change value d x x = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm (x (col i)),CharTwo.add_self_eq_zero,mul_zero]

omit [CharP k 2] in
theorem expand (d : Coeff k) (x y : V k) : value d x y =
    d 0 * (x 0 * y 1 + x 1 * y 0) +
    d 1 * (x 0 * y 2 + x 2 * y 0) +
    d 2 * (x 0 * y 3 + x 3 * y 0) +
    d 3 * (x 0 * y 4 + x 4 * y 0) +
    d 4 * (x 0 * y 5 + x 5 * y 0) +
    d 5 * (x 1 * y 2 + x 2 * y 1) +
    d 6 * (x 1 * y 3 + x 3 * y 1) +
    d 7 * (x 1 * y 4 + x 4 * y 1) +
    d 8 * (x 1 * y 5 + x 5 * y 1) +
    d 9 * (x 2 * y 3 + x 3 * y 2) +
    d 10 * (x 2 * y 4 + x 4 * y 2) +
    d 11 * (x 2 * y 5 + x 5 * y 2) +
    d 12 * (x 3 * y 4 + x 4 * y 3) +
    d 13 * (x 3 * y 5 + x 5 * y 3) +
    d 14 * (x 4 * y 5 + x 5 * y 4) := by
  simp [value,Fin.sum_univ_succ,row,col]; ring

abbrev E (i : Fin 6) : V k := Pi.single i 1

omit [CharP k 2] in
theorem entry (d : Coeff k) (i : Fin 15) : form d (E (row i)) (E (col i)) = d i := by
  change value d _ _ = _
  rw [expand]
  fin_cases i <;> simp [E,row,col]

omit [CharP k 2] in
theorem form_injective : Function.Injective (form (k := k)) := by
  intro d e h; funext i; rw [← entry d i,h,entry]

theorem represent (B : LinearMap.BilinForm k (V k)) (h : B.IsAlt) :
    ∃ d : Coeff k, B = form d := by
  let d : Coeff k := fun i => B (E (row i)) (E (col i))
  refine ⟨d,?_⟩
  have up (i j : Fin 6) (lt : i < j) : B (E i) (E j) = form d (E i) (E j) := by
    obtain ⟨u,rfl,rfl⟩ := (by decide : ∀ i j : Fin 6, i < j → ∃ u, row u = i ∧ col u = j) i j lt
    rw [entry]
  apply (Pi.basisFun k (Fin 6)).ext; intro i
  apply (Pi.basisFun k (Fin 6)).ext; intro j
  rw [Pi.basisFun_apply,Pi.basisFun_apply]
  change B (E i) (E j) = form d (E i) (E j)
  rcases lt_trichotomy i j with g | rfl | g
  · exact up i j g
  · rw [h.self_eq_zero,(alt d).self_eq_zero]
  · rw [← h.neg_eq,up j i g,(alt d).neg_eq]

/-- The first coordinate is λ, the second is t. -/
def a (l : k) : V k := ![l,0,0,0,0,0]

def b (u : Fin 5 → k) : Fin 5 → V k :=
  ![![u 0,0,1,0,0,0], ![u 1,0,1,0,0,0], ![u 2,0,0,1,0,0], ![u 3,0,0,1,0,0], ![u 4,0,1,0,1,0]]

def c (v : Fin 5 → k) : Fin 5 → V k :=
  ![![v 0,0,0,0,1,0], ![v 1,0,0,0,0,1], ![v 2,0,0,0,1,0], ![v 3,0,0,0,0,1], ![v 4,0,0,1,0,1]]

def e (u p : Fin 5 → k) : Fin 5 → V k :=
  ![![u 0,1,0,p 0,0,0], ![u 1,1,p 1,0,0,0], ![u 2,1,0,0,0,p 2],
    ![u 3,1,0,0,p 3,0], ![u 4,1,0,p 4,0,0]]

def f (v : Fin 5 → k) : Fin 5 → V k :=
  ![![v 0,0,1,0,0,0], ![v 1,0,0,1,0,0], ![v 2,0,0,0,1,0], ![v 3,0,0,0,0,1], ![v 4,0,1,0,0,0]]

def free (z : V k) : Coeff k :=
  ![z 0,0,0,0,0,z 1,z 2,z 3,z 4,z 5,0,0,0,0,z 5]

def std : Coeff k := free ![1,0,0,0,0,1]

def first (l : k) (u v : Fin 5 → k) (d : Coeff k) (i : Fin 5) : Fin 3 → k :=
  ![value d (a l) (b u i),value d (a l) (c v i),value d (b u i) (c v i)]

theorem first_free (l : k) (u v : Fin 5 → k) (z : V k) : first l u v (free z) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [first,expand,free,a,b,c,CharTwo.add_self_eq_zero]

variable {l : k} {u v w y r s : Fin 5 → k} {d : Coeff k}

theorem reduce_first (hl : l ≠ 0) (h : first l u v d = 0) : ∃ z, d = free z := by
  have m (i j) := congrFun (congrFun h i) j
  have h1 : d 1 = 0 := by simpa [first,a,b,c,expand,hl] using m 0 0
  have h2 : d 2 = 0 := by simpa [first,a,b,c,expand,hl] using m 2 0
  have h3 : d 3 = 0 := by simpa [first,a,b,c,expand,hl] using m 0 1
  have h4 : d 4 = 0 := by simpa [first,a,b,c,expand,hl] using m 1 1
  have k0 : d 10 = 0 := by simpa [first,b,c,expand,h1,h2,h3,h4] using m 0 2
  have k1 : d 11 = 0 := by simpa [first,b,c,expand,h1,h2,h3,h4] using m 1 2
  have k2 : d 12 = 0 := by simpa [first,b,c,expand,h1,h2,h3,h4] using m 2 2
  have k3 : d 13 = 0 := by simpa [first,b,c,expand,h1,h2,h3,h4] using m 3 2
  have t : d 9 + d 14 = 0 := by simpa [first,b,c,expand,h1,h2,h3,h4,k0,k1,k2,k3] using m 4 2
  have g : d 9 = d 14 := by rw [← CharTwo.neg_eq (d 14)]; exact eq_neg_of_add_eq_zero_left t
  refine ⟨![d 0,d 5,d 6,d 7,d 8,d 9],?_⟩
  funext i; fin_cases i <;> simp [free,h1,h2,h3,h4,k0,k1,k2,k3,g]

def P (l : k) (v r : Fin 5 → k) (i : Fin 5) : k := v i + l * r i

/-- The five wedge equations divided by the common nonzero A(a). -/
def second (l : k) (w y s r : Fin 5 → k) (d : Coeff k) (i : Fin 5) : k :=
  value d (e w (P l y r) i) (f y i) + s i * value d (a l) (f y i) + r i * value d (a l) (e w (P l y r) i)

omit [CharP k 2] in
theorem second_free (z : V k) (i : Fin 5) : second l w y s r (free z) i =
    (z 0 + z 5) * P l y r i + z (![1,2,3,4,1] i) := by
  fin_cases i <;> simp [second,a,e,f,free,expand,P] <;> ring

theorem kernel_iff (hl : l ≠ 0) (hp : P l y r 0 ≠ P l y r 4) :
    first l u v d = 0 ∧ second l w y s r d = 0 ↔ ∃ z : k, d = z • std := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨z,rfl⟩ := reduce_first hl h
    have m (i : Fin 5) : (z 0 + z 5) * P l y r i + z (![1,2,3,4,1] i) = 0 :=
      (second_free (w := w) (s := s) z i).symm.trans (congrFun g i)
    have ht : (z 0 + z 5) * (P l y r 0 - P l y r 4) = 0 := by
      rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel ((m 0).trans (m 4).symm))
    have a0 := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hp)
    have eq : z 0 = z 5 := (eq_neg_of_add_eq_zero_left a0).trans (CharTwo.neg_eq _)
    simp only [a0,zero_mul,zero_add] at m
    have h1 : z 1 = 0 := m 0
    have h2 : z 2 = 0 := m 1
    have h3 : z 3 = 0 := m 2
    have h4 : z 4 = 0 := m 3
    refine ⟨z 5,?_⟩
    funext i; fin_cases i <;> simp [std,free,eq,h1,h2,h3,h4]
  · rintro ⟨z,rfl⟩
    have g : z • (std : Coeff k) = free ![z,0,0,0,0,z] := by
      funext i; fin_cases i <;> simp [std,free]
    rw [g]
    refine ⟨first_free _ _ _ _,?_⟩
    funext i; rw [second_free,Pi.zero_apply]
    fin_cases i <;> simp [CharTwo.add_self_eq_zero]

omit [CharP k 2] in
theorem value_add (d g : Coeff k) (x y : V k) : value (d+g) x y = value d x y + value g x y := by
  simp [value,add_mul,Finset.sum_add_distrib]

omit [CharP k 2] in
theorem value_smul (t : k) (d : Coeff k) (x y : V k) : value (t • d) x y = t * value d x y := by
  simp [value,Finset.mul_sum,mul_assoc]

def rows15 (l : k) (u v : Fin 5 → k) : Coeff k →ₗ[k] Fin 5 → Fin 3 → k where
  toFun := first l u v
  map_add' d g := by funext i j; fin_cases j <;> simp [first,value_add]
  map_smul' t d := by funext i j; fin_cases j <;> simp [first,value_smul]

def rows20 (l : k) (u v w y s r : Fin 5 → k) :=
  (rows15 l u v).prod (show Coeff k →ₗ[k] Fin 5 → k from {
    toFun := second l w y s r
    map_add' := by intro d g; funext i; simp [second,value_add]; ring
    map_smul' := by intro t d; funext i; simp [second,value_smul]; ring })

theorem rank15 (hl : l ≠ 0) (u v : Fin 5 → k) : finrank k (rows15 l u v).range = 9 := by
  let F : V k →ₗ[k] Coeff k := {
    toFun := free
    map_add' := by intro x y; funext i; fin_cases i <;> simp [free]
    map_smul' := by intro t d; funext i; fin_cases i <;> simp [free] }
  have inj : Function.Injective F := by
    intro x y h
    let R := fun z : Coeff k => ![z 0,z 5,z 6,z 7,z 8,z 9]
    have left (z) : R (F z) = z := by funext i; fin_cases i <;> rfl
    exact (left x).symm.trans ((congrArg R h).trans (left y))
  have h : ker (rows15 l u v) = range F := by
    ext d
    exact ⟨fun g => (reduce_first hl g).imp fun _ h => h.symm, by rintro ⟨x,rfl⟩; exact first_free _ _ _ _⟩
  have g := (rows15 l u v).finrank_range_add_finrank_ker
  rw [h,LinearMap.finrank_range_of_inj inj] at g
  simp [V,Coeff] at g
  omega

theorem rank20 (hl : l ≠ 0) (hp : P l y r 0 ≠ P l y r 4) (u v w s : Fin 5 → k) :
    finrank k (rows20 l u v w y s r).range = 14 := by
  have h : ker (rows20 l u v w y s r) = k ∙ (std : Coeff k) := by
    ext d
    rw [rows20,ker_prod,Submodule.mem_inf,mem_ker,mem_ker,Submodule.mem_span_singleton]
    exact (kernel_iff hl hp).trans (exists_congr fun _ => eq_comm)
  have nz : (std : Coeff k) ≠ 0 := fun h => one_ne_zero (show (1 : k) = 0 from congrFun h 0)
  have g := (rows20 l u v w y s r).finrank_range_add_finrank_ker
  rw [h,finrank_span_singleton nz] at g
  simp [Coeff] at g
  omega

omit [CharP k 2] in
theorem standard (x y : V k) : form std x y = x 0*y 1 + x 1*y 0 +
    (x 2*y 3 + x 3*y 2) + (x 4*y 5 + x 5*y 4) := by
  change value std x y = _
  simp [expand,std,free]

/-- Note 196, uniqueness for arbitrary alternating bilinear forms. -/
theorem rigid (hl : l ≠ 0) (hp : P l y r 0 ≠ P l y r 4)
    (B : LinearMap.BilinForm k (V k)) (altB : B.IsAlt)
    (h : ∀ i, B (a l) (b u i) = 0 ∧ B (a l) (c v i) = 0 ∧ B (b u i) (c v i) = 0)
    (g : ∀ i, B (e w (P l y r) i) (f y i) + s i * B (a l) (f y i) +
      r i * B (a l) (e w (P l y r) i) = 0) : ∃ t : k, B = t • form std := by
  obtain ⟨d,rfl⟩ := represent B altB
  have p : first l u v d = 0 := by
    funext i j
    fin_cases j
    · exact (h i).1
    · exact (h i).2.1
    · exact (h i).2.2
  obtain ⟨t,rfl⟩ := (kernel_iff hl hp).mp ⟨p,funext g⟩
  refine ⟨t,?_⟩
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  exact value_smul t std x y

end LieCharTwo.TenTriples
