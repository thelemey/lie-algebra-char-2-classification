import LieCharTwo.SectionWeights

namespace LieCharTwo.SwitchTriple

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

variable {V : Type*} [AddCommGroup V] [Module k V] (M : Submodule k V)
  (φ ψ η : V →ₗ[k] k)

def Test : Prop := ∀ r s t : k, (∀ x ∈ M, r*φ x + s*ψ x + t*η x = 0) → r = 0 ∧ s = 0 ∧ t = 0

def rows : Fin 3 → M →ₗ[k] k := ![φ.comp M.subtype,ψ.comp M.subtype,η.comp M.subtype]

theorem iff_independent : Test M φ ψ η ↔ LinearIndependent k (rows M φ ψ η) := by
  rw [Fintype.linearIndependent_iff]
  have eval (c : Fin 3 → k) (x : M) :
      (∑ i, c i • rows M φ ψ η i) x = c 0 * φ x + c 1 * ψ x + c 2 * η x := by
    simp [Fin.sum_univ_succ,rows,add_assoc]
  constructor
  · intro h c e
    have q := h (c 0) (c 1) (c 2) fun x m => by
      exact (eval c ⟨x,m⟩).symm.trans (LinearMap.congr_fun e ⟨x,m⟩)
    intro i; fin_cases i
    · exact q.1
    · exact q.2.1
    exact q.2.2
  intro h r s t m
  have e := h ![r,s,t] (by
    apply LinearMap.ext
    intro x; rw [eval]; exact m _ x.property)
  exact ⟨e 0,e 1,e 2⟩

def Free (a b c : Index n) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ a+b

variable {T : Frame k L n} (p : Data T) {a b c : Index n}

def Good (p : Data T) (a b c : Index n) := Test T.H (p.χ a) (p.χ b) (p.χ c)

theorem pair (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) (r s : k)
    (e : ∀ x ∈ T.H, r * p.χ a x + s * p.χ b x = 0) : r = 0 ∧ s = 0 := by
  obtain ⟨x,m,g⟩ := SectionWeights.cross p na nb ne
  obtain ⟨y,l,u⟩ := SectionWeights.cross p nb na ne.symm
  have f := e x (SectionWeights.sub T a m)
  have w := e y (SectionWeights.sub T b l)
  rw [diag p a _ m,mul_zero,zero_add] at f
  rw [diag p b _ l,mul_zero,add_zero] at w
  exact ⟨(mul_eq_zero.mp w).resolve_right u,(mul_eq_zero.mp f).resolve_right g⟩

theorem bad (g : Free a b c) (e : ¬ Good p a b c) {x : L} (m : x ∈ T.H)
    (u : p.χ a x = 0) (v : p.χ b x = 0) : p.χ c x = 0 := by
  by_contra f
  apply e
  intro r s t h
  have w := h x m
  rw [u,v,mul_zero,mul_zero,zero_add,zero_add] at w
  obtain rfl := (mul_eq_zero.mp w).resolve_right f
  exact ⟨(pair p g.1 g.2.1 g.2.2.2.1 r s (by simpa using h)).1,
    (pair p g.1 g.2.1 g.2.2.2.1 r s (by simpa using h)).2,rfl⟩

theorem witness (g : Free a b c) (e : Good p a b c) :
    ∃ x ∈ T.H, p.χ a x = 0 ∧ p.χ b x = 0 ∧ p.χ c x ≠ 0 := by
  obtain ⟨y,m,d⟩ := SectionWeights.cross p g.1 g.2.1 g.2.2.2.1
  obtain ⟨z,l,u⟩ := SectionWeights.cross p g.2.1 g.1 g.2.2.2.1.symm
  have my := SectionWeights.sub T a m
  have mz := SectionWeights.sub T b l
  by_contra! h
  have r : -(1 : k) = 0 := by
    refine (e (p.χ c z / p.χ a z) (p.χ c y / p.χ b y) (-1) ?_).2.2
    intro x t
    let A := p.χ a x / p.χ a z
    let B := p.χ b x / p.χ b y
    have w := h (x - A • z - B • y)
      (T.H.sub_mem (T.H.sub_mem t (T.H.smul_mem _ mz)) (T.H.smul_mem _ my))
      (by simp [A,diag p a _ m,div_mul_cancel₀ _ u])
      (by simp [B,diag p b _ l,div_mul_cancel₀ _ d])
    simp only [map_sub,map_smul,smul_eq_mul,A,B] at w
    simp only [div_eq_mul_inv] at w ⊢
    linear_combination -w
  exact neg_ne_zero.mpr one_ne_zero r

end LieCharTwo.SwitchTriple
