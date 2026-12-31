import LieCharTwo.SwitchTriple
import LieCharTwo.SwitchOpen
import LieCharTwo.SwitchCurve

namespace LieCharTwo.SwitchGain

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}

open SwitchTriple Filter PencilOpen

variable {T : Frame k L n} (p : Data T) {i a b c : Index n} {q : Index n → k}
  (P : SwitchCurve.Path q)

def shift (i j : Index n) (t : k) : L →ₗ[k] k := p.χ j + P.c j t • p.χ i

def test (i a b c : Index n) (t : k) := Test T.H (shift p P i a t) (shift p P i b t) (shift p P i c t)

theorem open_test (i a b c : Index n) {t : k} (h : test p P i a b c t) :
    ∀ᶠ u in cofinite, test p P i a b c u := by
  let f (t : k) := rows T.H (shift p P i a t) (shift p P i b t) (shift p P i c t)
  have poly (j) : Curve k 1 (fun t => (shift p P i j t).comp T.H.subtype) := by
    simp only [shift,LinearMap.add_comp,LinearMap.smul_comp]
    exact .add (.point _) (.scale (P.poly j) (.point _))
  have g : ∀ j, Curve k 1 (fun t => f t j) := by
    intro j; fin_cases j
    · exact poly a
    · exact poly b
    exact poly c
  unfold test at h ⊢
  simp only [iff_independent] at h ⊢
  exact SwitchOpen.independent f g h

theorem keep (i : Index n) (e : Good p a b c) : ∀ᶠ t in cofinite, test p P i a b c t := by
  apply open_test _ _ _ _ _ _ (t := 0)
  simpa only [Good,test,shift,P.start,zero_smul,add_zero] using e

theorem bit {t : k} (h : P.u t = 0) (a b : Index n) :
    ∃ j, (j = b ∨ j = a+b) ∧ ∀ x, p.χ j x = p.χ b x + P.c b t * p.χ a x := by
  have e := P.eq b t
  rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul,pow_two] at e
  have m : P.c b t * (P.c b t + 1) = 0 := by
    rw [mul_add,mul_one]; simpa using e
  rcases mul_eq_zero.mp m with g|g
  · exact ⟨b,Or.inl rfl,fun x => by rw [g,zero_mul,add_zero]⟩
  have f : P.c b t = 1 := add_right_cancel (g.trans (PencilElimination.twice (k := k) 1).symm)
  exact ⟨a+b,Or.inr rfl,fun x => by rw [p.sum,f,one_mul,add_comm]⟩

theorem gain {z : L} (m : z ∈ T.H) (n : p.χ i z ≠ 0)
    (u : p.χ a z = 0) (v : p.χ b z = 0) (w : p.χ c z = 0) (g : Free a b c)
    {t : k} (h : P.u t = 0) (d : P.c a t = 1) : test p P i a b c t := by
  obtain ⟨j,hj,e⟩ := bit p P h a b
  obtain ⟨l,hl,f⟩ := bit p P h a c
  obtain ⟨na,nb,nc,ab,ac,bc,ne⟩ := g
  have jn : j ≠ 0 := by rcases hj with rfl|rfl; exact nb; exact SectionWeights.nz ab
  have ln : l ≠ 0 := by rcases hl with rfl|rfl; exact nc; exact SectionWeights.nz ac
  have jl : j ≠ l := by
    rcases hj with rfl|rfl <;> rcases hl with rfl|rfl
    · exact bc
    · intro s; apply ne; rw [s,SectionWeights.back]
    · exact ne.symm
    exact fun s => bc (add_left_cancel s)
  intro r s e' B
  simp only [shift,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,d,one_mul] at B
  have y := B z m
  rw [u,v,w,zero_add,zero_add,zero_add] at y
  have lz : r + s * P.c b t + e' * P.c c t = 0 := by
    apply mul_right_cancel₀ n
    rw [zero_mul,add_mul,add_mul,mul_assoc s,mul_assoc e']; exact y
  have q := pair p jn ln jl s e' (fun x mx => by
    rw [e,f]
    have zero : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    linear_combination B x mx + p.χ a x * lz - p.χ i x * lz -
      (r * p.χ a x) * zero)
  rw [q.1,q.2,zero_mul,zero_mul,add_zero,add_zero] at lz
  exact ⟨lz,q⟩

end LieCharTwo.SwitchGain
