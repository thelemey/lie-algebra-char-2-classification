import LieCharTwo.FiveLayers

namespace LieCharTwo.FiveFactors

open Module OddGlobal OddProducts FiveLayers

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  {A B S O Y M U : Submodule k L} (p : Laws S O Y M U)

local notation "f" => F O Y M U

include p in
theorem bottom (h : product O O = S) : product (f (-1)) (f (-1)) ⊔ f (-1) = f (-2) := by
  have wo : O ≤ f (-1) := le_sup_right
  have a : product O O ≤ product (f (-1)) (f (-1)) := by
    have g : Rel (f (-1)) (f (-1)) (product (f (-1)) (f (-1))) := span.mp le_rfl
    exact span.mpr (fun x hx y hy => g x (wo hx) y (wo hy))
  rw [h] at a
  exact top_unique (p.co.sup_eq_top ▸ sup_le_sup a wo : (⊤ : Submodule k L) ≤ _)

include p in
theorem faithful (ker : ∀ x ∈ S, (∀ v ∈ M, ⁅x,v⁆ = 0) → x ∈ U) (x : L) (hx : x ∈ f 0)
    (kill : ∀ v ∈ f 1, ⁅x,v⁆ ∈ f 2) : x ∈ f 1 := by
  obtain ⟨y,hy,m,hm,rfl⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ M from hx)
  have kx : y ∈ U := by
    apply ker _ (p.ys hy)
    intro v hv
    have a : ⁅y+m,v⁆ ∈ U := kill v (show v ∈ M ⊔ U from Submodule.mem_sup_left hv)
    rw [add_lie] at a
    exact Submodule.disjoint_def.mp p.co.disjoint _ (p.ys (p.uy (by simpa using U.sub_mem a (p.mm m hm v hv))))
      (p.mo (p.ym y hy v hv))
  exact Submodule.add_mem _ (Submodule.mem_sup_right kx) (Submodule.mem_sup_left hm)

abbrev Piece (g : ℤ → Submodule k L) (i : ℤ) := (g i) ⧸ (g (i+1)).comap (g i).subtype

variable [FiniteDimensional k L]

theorem dim (g : ℤ → Submodule k L) (h : Antitone g) (i : ℤ) :
    finrank k (Piece g i) + finrank k (g (i+1)) = finrank k (g i) := by
  have a := ((g (i+1)).comap (g i).subtype).finrank_quotient_add_finrank
  rwa [(Submodule.equivMapOfInjective (g i).subtype (g i).subtype_injective _).finrank_eq,
    Submodule.map_comap_eq_of_le (by simpa using h (show i ≤ i+1 by omega))] at a

theorem plus (h : Disjoint A B) : finrank k (A ⊔ B : Submodule k L) = finrank k A + finrank k B := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [disjoint_iff.mp h] at a
  simpa using a

include p in
theorem sizes (s : finrank k S = 27) (o : finrank k O = 32) (y : finrank k Y = 24)
    (m : finrank k M = 16) (u : finrank k U = 3) :
    finrank k (Piece f (-2)) = 3 ∧ finrank k (Piece f (-1)) = 16 ∧ finrank k (Piece f 0) = 21 ∧
    finrank k (Piece f 1) = 16 ∧ finrank k (Piece f 2) = 3 := by
  have a : finrank k (f (-2)) = 59 := by
    change finrank k (⊤ : Submodule k L) = 59
    rw [← p.co.sup_eq_top,plus p.co.disjoint,s,o]
  have b : finrank k (f (-1)) = 56 := by
    change finrank k (Y ⊔ O : Submodule k L) = 56
    rw [plus (p.co.disjoint.mono_left p.ys),y,o]
  have c : finrank k (f 0) = 40 := by
    change finrank k (Y ⊔ M : Submodule k L) = 40
    rw [plus (p.co.disjoint.mono p.ys p.mo),y,m]
  have d : finrank k (f 1) = 19 := by
    change finrank k (M ⊔ U : Submodule k L) = 19
    rw [plus (p.co.disjoint.symm.mono p.mo (p.uy.trans p.ys)),m,u]
  have e : finrank k (f 2) = 3 := u
  have z : finrank k (f 3) = 0 := by change finrank k (⊥ : Submodule k L) = 0; simp
  have get (i : ℤ) {l r : ℕ} (hl : finrank k (f i) = l) (hr : finrank k (f (i+1)) = r) :
      finrank k (Piece f i) = l-r := by
    have := dim f (anti p) i
    omega
  exact ⟨get (-2) a b,get (-1) b c,get 0 c d,get 1 d e,get 2 e z⟩

end LieCharTwo.FiveFactors
