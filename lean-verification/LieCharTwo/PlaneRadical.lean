import LieCharTwo.PlaneModel

namespace LieCharTwo.PlaneRadical

open LieAlgebra PlaneModel

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (J : LieIdeal k L)

variable {Q : Type*} [LieRing Q] [LieAlgebra k Q] (p : Plane k Q)

include p in
theorem span (V : Submodule k Q) (h : ∀ u v : Q, ⁅u,v⁆ ∈ V) (w : Q) : w ∈ V := by
  obtain ⟨x,hx,nx⟩ := p.nx
  obtain ⟨y,hy,ny⟩ := p.ny
  obtain ⟨u,hu⟩ := p.dx x hx nx
  obtain ⟨v,hv⟩ := p.dy y hy ny
  obtain ⟨a,b,r,hr,s,hs,t,ht,rfl⟩ := p.cover w
  have A : p.H ∈ V := hu ▸ h u x
  have B : p.K ∈ V := hv ▸ h v y
  have R : r ∈ V := (p.kx r hr) ▸ h p.K r
  have S : s ∈ V := (p.hy s hs) ▸ h p.H s
  have T : t ∈ V := (p.hz t ht) ▸ h p.H t
  exact V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.smul_mem a A) (V.smul_mem b B)) R) S) T

include p in
theorem impossible (f : L →ₗ⁅k⁆ Q) (onto : Function.Surjective f) [IsSolvable L] : False := by
  have all (n : ℕ) (u : Q) : u ∈ (derivedSeries k L n).toSubmodule.map f.toLinearMap := by
    induction n generalizing u with
    | zero =>
      obtain ⟨x,rfl⟩ := onto u
      exact ⟨x,show x ∈ (⊤ : LieIdeal k L) from trivial,rfl⟩
    | succ n ih =>
      apply span p
      intro x y
      obtain ⟨v,hv,rfl⟩ := ih x
      obtain ⟨w,hw,rfl⟩ := ih y
      refine ⟨⁅v,w⁆,?_,LieHom.map_lie f v w⟩
      change ⁅v,w⁆ ∈ derivedSeriesOfIdeal k L (n+1) ⊤
      rw [derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie (I := derivedSeries k L n) (N := derivedSeries k L n) hv hw
  obtain ⟨n,e⟩ := IsSolvable.solvable k L
  obtain ⟨x,_,nx⟩ := p.nx
  obtain ⟨y,hy,rfl⟩ := all n x
  rw [e] at hy
  have yy : y = 0 := hy
  exact nx (by rw [yy,map_zero])

theorem equal (q : Plane k (L ⧸ J)) [IsSolvable J] : radical k L = J := by
  apply le_antisymm _ (le_sSup (s := {I : LieIdeal k L | IsSolvable I}) (a := J) (by exact inferInstanceAs (IsSolvable J)))
  apply sSup_le
  intro I hI
  have : IsSolvable I := hI
  let := PlaneModel.simple q
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieIdeal.map J.mkQ I) with e|e
  · intro x hx
    have g := LieIdeal.mem_map (f := J.mkQ) hx
    rw [e] at g
    exact (Submodule.Quotient.mk_eq_zero J.toSubmodule).mp g
  exfalso
  apply impossible q (J.mkQ.comp I.incl)
  intro x
  exact LieIdeal.mem_map_of_surjective (f := J.mkQ) (I := I) J.toSubmodule.mkQ_surjective
    (show x ∈ LieIdeal.map J.mkQ I by rw [e]; trivial)

end LieCharTwo.PlaneRadical
