import LieCharTwo.TenExtension

namespace LieCharTwo.TenTriples
open Module LinearMap
variable {k : Type*} [Field k] [CharP k 2]

open Matrix

/-- Entries above the diagonal, in the order ab, ac, bc. -/
def three (x y z : k) : Matrix (Fin 3) (Fin 3) k := !![0,x,y;x,0,z;y,z,0]

variable {x y z : k}

theorem radical3 (nz : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ker (three x y z).mulVecLin = k ∙ ![z,y,x] := by
  ext v
  rw [mem_ker,Matrix.mulVecLin_apply,Submodule.mem_span_singleton]
  constructor
  · intro h
    have g (i) := congrFun h i
    have a := g 0; have b := g 1; have c := g 2
    simp [three,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at a b c
    have t {u v : k} (h : u+v=0) : u=v := by
      simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
    replace a := t a; replace b := t b; replace c := t c
    by_cases q : x = 0
    · by_cases r : y = 0
      · have d : z ≠ 0 := fun h => nz ⟨q,r,h⟩
        refine ⟨v 0 / z,?_⟩
        funext i; fin_cases i <;> simp [div_mul_eq_mul_div,div_eq_iff d] <;> grind
      refine ⟨v 1 / y,?_⟩
      funext i; fin_cases i <;> simp [div_mul_eq_mul_div,div_eq_iff r] <;> grind
    refine ⟨v 2 / x,?_⟩
    funext i; fin_cases i <;> simp [div_mul_eq_mul_div,div_eq_iff q] <;> grind
  rintro ⟨t,rfl⟩
  rw [Matrix.mulVec_smul]
  suffices three x y z *ᵥ ![z,y,x] = 0 by rw [this,smul_zero]
  funext i; fin_cases i <;> simp [three,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,mul_comm,CharTwo.add_self_eq_zero]

theorem rank3 (nz : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) : finrank k (three x y z).mulVecLin.range = 2 := by
  have t := (three x y z).mulVecLin.finrank_range_add_finrank_ker
  have h : ![z,y,x] ≠ (0 : Fin 3 → k) := fun e => nz ⟨congrFun e 2,congrFun e 1,congrFun e 0⟩
  rw [radical3 nz,finrank_span_singleton h] at t
  simp at t
  exact t

variable [PerfectRing k 2]

/-- The squared row space of three independent columns is the full space. -/
theorem full3 {X : Fin 3 → V k} (h : LinearIndependent k X) (v : Fin 3 → k) :
    ∃ f : V k →ₗ[k] k, ∀ i, (f (X i))^2 = v i := by
  let b := Module.Basis.span h
  let w := fun i => (frobeniusEquiv k 2).symm (v i)
  obtain ⟨f,e⟩ := (b.constr k w).exists_extend
  refine ⟨f,fun i => ?_⟩
  have t := LinearMap.congr_fun e (b i)
  rw [Module.Basis.constr_basis] at t
  have t0 : f (X i) = w i := by simpa [b] using t
  rw [t0]; exact (frobeniusEquiv k 2).apply_symm_apply (v i)

omit [PerfectRing k 2] in
theorem wedge (s r x y z : k) :
    (∃ a b c, x = b+s*a ∧ y = c+r*a ∧ z = s*c+r*b) ↔ z+s*y+r*x = 0 := by
  constructor
  · rintro ⟨a,b,c,rfl,rfl,rfl⟩
    rw [show s*c+r*b+s*(c+r*a)+r*(b+s*a) = (s*c+r*b+s*r*a)+(s*c+r*b+s*r*a) by ring,
      CharTwo.add_self_eq_zero]
  · intro h
    have g := eq_neg_of_add_eq_zero_left (show z+(s*y+r*x) = 0 by rwa [← add_assoc])
    exact ⟨0,x,y,by simp,by simp,by simpa [CharTwo.neg_eq] using g⟩

/-- Inputs of 196 §4 from 187 (1), 188 (1), 189 (1), with A normalized to (1,s,r). -/
def Local (X : Fin 3 → V k) (s r x y z : k) (out comm : ℕ) :=
  ∃ (N : Submodule k (Fin 3 → k)) (ε : ℕ),
    (∀ v, v ∈ N ↔ ∃ f : V k →ₗ[k] k, ∀ i, (f (X i))^2 = v i) ∧
    out + finrank k N + ε = 8 ∧
    (ε = 0 ↔ ∃ u ∈ N, x = u 1+s*u 0 ∧ y = u 2+r*u 0 ∧ z = s*u 2+r*u 1) ∧
    comm + 2 * finrank k N = 6 + finrank k (three x y z).mulVecLin.range

theorem detect {X : Fin 3 → V k} (h : LinearIndependent k X) {s r : k} {out comm : ℕ}
    (t : Local X s r x y z out comm) :
    (out = 5 ↔ z+s*y+r*x = 0) ∧ (comm = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0) ∧
    (comm = 2 ↔ ¬ (x = 0 ∧ y = 0 ∧ z = 0)) := by
  obtain ⟨N,ε,a,b,c,d⟩ := t
  have top : N = ⊤ := top_unique fun v _ => (a v).mpr (full3 h v)
  have dim : finrank k N = 3 := by rw [top,finrank_top]; simp
  rw [dim] at b d
  constructor
  · rw [← wedge,show out = 5 ↔ ε = 0 by omega,c]
    constructor
    · rintro ⟨u,_,e⟩; exact ⟨u 0,u 1,u 2,e⟩
    · rintro ⟨i,j,l,e⟩; exact ⟨![i,j,l],by rw [top]; trivial,e⟩
  by_cases q : x = 0 ∧ y = 0 ∧ z = 0
  · obtain ⟨rfl,rfl,rfl⟩ := q
    have t : (three (0:k) 0 0).mulVecLin = 0 := by
      ext i j; simp [three,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]; fin_cases j <;> simp
    rw [t,LinearMap.range_zero,finrank_bot] at d
    simp; omega
  rw [rank3 q] at d
  simp [q]; omega

/-- The projective conclusion uses only the two measured types (5,0) and (5,2). -/
theorem recognize {l : k} {u v w y s r s₁ r₁ : Fin 5 → k}
    (hl : l ≠ 0) (hp : P l y r 0 ≠ P l y r 4)
    (B : LinearMap.BilinForm k (V k)) (altB : B.IsAlt)
    (h : ∀ i, Local ![a l,b u i,c v i] (s₁ i) (r₁ i)
      (B (a l) (b u i)) (B (a l) (c v i)) (B (b u i) (c v i)) 5 0)
    (g : ∀ i, Local ![a l,e w (P l y r) i,f y i] (s i) (r i)
      (B (a l) (e w (P l y r) i)) (B (a l) (f y i)) (B (e w (P l y r) i) (f y i)) 5 2) :
    ∃ t : k, t ≠ 0 ∧ B = t • form std := by
  have d := (triples hl hp u v w s).2.2
  obtain ⟨t,tb⟩ := rigid hl hp B altB
    (fun i => (detect (d i).1 (h i)).2.1.mp rfl)
    (fun i => (detect (d i).2.1 (g i)).1.mp rfl)
  refine ⟨t,?_,tb⟩
  intro z
  apply (detect (d 0).2.1 (g 0)).2.2.mp rfl
  simp [tb,z]

/-- Conversely the standard form has exactly these local invariants. -/
theorem signatures {l : k} {u v w y s r s₁ r₁ : Fin 5 → k}
    (hl : l ≠ 0) (hp : P l y r 0 ≠ P l y r 4) (i : Fin 5) {a₁ b₁ a₂ b₂ : ℕ}
    (h : Local ![a l,b u i,c v i] (s₁ i) (r₁ i)
      (form std (a l) (b u i)) (form std (a l) (c v i)) (form std (b u i) (c v i)) a₁ b₁)
    (g : Local ![a l,e w (P l y r) i,f y i] (s i) (r i)
      (form std (a l) (e w (P l y r) i)) (form std (a l) (f y i))
      (form std (e w (P l y r) i) (f y i)) a₂ b₂) :
    a₁ = 5 ∧ b₁ = 0 ∧ a₂ = 5 ∧ b₂ = 2 := by
  obtain ⟨m,n,d⟩ := triples hl hp u v w s
  have p := detect (d i).1 h
  have q := detect (d i).2.1 g
  have z : form std (a l) (b u i) = 0 := congrFun (congrFun m i) 0
  have t : form std (a l) (c v i) = 0 := congrFun (congrFun m i) 1
  have f0 : form std (b u i) (c v i) = 0 := congrFun (congrFun m i) 2
  exact ⟨p.1.mpr (by simp [z,t,f0]),p.2.1.mpr ⟨z,t,f0⟩,q.1.mpr (congrFun n i),
    q.2.2.mpr fun e => (d i).2.2 e.1⟩

end LieCharTwo.TenTriples
