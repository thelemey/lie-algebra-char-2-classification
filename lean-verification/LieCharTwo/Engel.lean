import LieCharTwo.Spectrum
import LieCharTwo.RootForms

namespace LieCharTwo
open Module LinearMap
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem nil_of_spectrum [IsAlgClosed k] (A : End k V)
    (h : ∀ x : V, x ≠ 0 → ∀ c : k, A x = c • x → c = 0) : IsNilpotent A := by
  obtain ⟨n,hn⟩ := stable_power A
  let U := range (A^n)
  by_cases hu : U = ⊥
  · exact ⟨n,range_eq_bot.mp hu⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu
  have st : ∀ x ∈ U, A x ∈ U := by
    rintro _ ⟨v,rfl⟩
    exact ⟨A v, by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp A, ← pow_succ, ← pow_succ']⟩
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (A.restrict st)
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have eq : A x = c • x.val := congrArg Subtype.val hx.apply_eq_smul
  rw [h _ (fun g => hx.2 (Subtype.ext g)) _ eq, zero_smul] at eq
  obtain ⟨v,hv⟩ := x.2
  exfalso
  apply hx.2
  apply Subtype.ext
  rw [← hv]
  apply hn (x := v)
  rw [mem_ker,pow_succ',mul_apply_eq_comp,hv,eq]

/-- Engel's theorem in the common-filtration formulation. -/
theorem engel_strict {ι : Type*} (N : ι → End k V)
    (zero : ∃ t, N t = 0) (add : ∀ t u, ∃ s, N s = N t + N u)
    (smul : ∀ (c : k) t, ∃ s, N s = c • N t) (lie : ∀ t u, ∃ s, N s = ⁅N t,N u⁆)
    (nil : ∀ t, IsNilpotent (N t)) : StrictFamily N := by
  let S : LieSubalgebra k (End k V) := {
    carrier := Set.range N
    zero_mem' := zero
    add_mem' := by rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact add t u
    smul_mem' := by rintro c _ ⟨t,rfl⟩; exact smul c t
    lie_mem' := by rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact lie t u }
  have en : LieModule.IsNilpotent S V := by
    apply (LieModule.isNilpotent_iff_forall (R := k)).mpr
    rintro ⟨_,i,rfl⟩
    exact nil i
  obtain ⟨n,hn⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top k).mp en
  let F (i) := LieSubmodule.ucs i (⊥ : LieSubmodule k S V)
  refine ⟨fun i => (F i).toSubmodule, ?_,⟨n,?_⟩,?_⟩
  · dsimp only; rw [show F 0 = ⊥ from LieSubmodule.ucs_zero _]; rfl
  · dsimp only; rw [show F n = ⊤ from hn]; rfl
  · intro j t x hx
    change x ∈ LieSubmodule.ucs (j+1) (⊥ : LieSubmodule k S V) at hx
    rw [LieSubmodule.ucs_succ] at hx
    exact ((F j).mem_normalizer x).mp hx ⟨N t,t,rfl⟩

end LieCharTwo
namespace LieCharTwo.Frame
open Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} {a : Index 2}

theorem ad_central {n : ℕ} {S : Frame k L n} {t : L} (ht : t ∈ S.H) : ad k L t ∈ S.C := by
  refine ⟨ad_mem _,fun i => ?_⟩
  have g : S.op i t = 0 := by simpa using ht i
  rw [bracket_ad,g,map_zero]

variable [FiniteDimensional k L] [IsAlgClosed k]

/-- A single H-eigenline on a weight space of a maximal torus gives a common
strict filtration for the scalar-corrected action on the entire space. -/
theorem strict_of_line (rank : HasRank k L 2) (ha : a ≠ 0) (r : L →ₗ[k] k)
    {v : L} (hv : v ∈ T.X a) (hn : v ≠ 0) (h : ∀ t ∈ T.H, ⁅t,v⁆ = r t • v) :
    StrictFamily (T.adjust a r) := by
  have ev (t : T.H) (x : T.X a) : (T.adjust a r t x).val = ⁅t.val,x.val⁆ - r t • x.val := by
    change ad k L t x - r t • x.val = _
    rw [ad_apply]
  apply engel_strict
  · refine ⟨0,?_⟩; ext x; simp [ev]
  · intro t u; refine ⟨t+u,?_⟩; ext x; simp [ev,add_lie,add_smul]; abel
  · intro c t; refine ⟨c • t,?_⟩; ext x; simp [ev,smul_lie,smul_sub,smul_smul]
  · intro t u
    have g := T.same_mem_H (a := 0) t.2 u.2
    have zero : r ⁅t.val,u.val⁆ = 0 := by
      apply (smul_eq_zero.mp (show r ⁅t.val,u.val⁆ • v = 0 from ?_)).resolve_right hn
      rw [← h _ g,twice_lie k,h _ u.2,h _ t.2,lie_smul,lie_smul,h _ t.2,h _ u.2,
        smul_comm,double_zero k]
    refine ⟨⟨⁅t.val,u.val⁆,g⟩,?_⟩
    ext x
    change (T.adjust a r _ x).val = (T.adjust a r t (T.adjust a r u x)).val -
      (T.adjust a r u (T.adjust a r t x)).val
    simp only [ev,zero,zero_smul,sub_zero,lie_sub,lie_smul,smul_sub]
    rw [leibniz_lie,smul_comm (r t) (r u)]
    abel
  · intro t
    apply nil_of_spectrum
    intro x nx c hc
    have g : ad k L t x = (c + r t) • x.val := by
      rw [ad_apply,add_smul,← sub_eq_iff_eq_add,← ev,hc]; rfl
    have q := single rank (ad_central (S := T) t.2) ha x.2 hv
      (fun he => nx (Subtype.ext he)) hn g (show ad k L t v = r t • v by rw [ad_apply,h _ t.2])
    exact add_eq_right.mp q

end LieCharTwo.Frame
