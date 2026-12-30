import Mathlib

namespace LieCharTwo.PlaneModel

open Module

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- The nonzero weights of a two-dimensional torus, with normalized diagonals. -/
structure Plane (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] where
  H : L
  K : L
  X : Submodule k L
  Y : Submodule k L
  Z : Submodule k L
  hx : ∀ x ∈ X, ⁅H,x⁆ = 0
  kx : ∀ x ∈ X, ⁅K,x⁆ = x
  hy : ∀ y ∈ Y, ⁅H,y⁆ = y
  ky : ∀ y ∈ Y, ⁅K,y⁆ = 0
  hz : ∀ z ∈ Z, ⁅H,z⁆ = z
  kz : ∀ z ∈ Z, ⁅K,z⁆ = z
  hk : ⁅H,K⁆ = 0
  nx : ∃ x ∈ X, x ≠ 0
  ny : ∃ y ∈ Y, y ≠ 0
  nz : ∃ z ∈ Z, z ≠ 0
  dx : ∀ x ∈ X, x ≠ 0 → ∃ w : L, ⁅w,x⁆ = H
  dy : ∀ x ∈ Y, x ≠ 0 → ∃ w : L, ⁅w,x⁆ = K
  dz : ∀ x ∈ Z, x ≠ 0 → ∃ w : L, ⁅w,x⁆ = H + K
  cover : ∀ u : L, ∃ a b : k, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, u = a • H + b • K + x + y + z
  squares : ∀ u : L, ∃ v : L, ∀ w : L, ⁅u,⁅u,w⁆⁆ = ⁅v,w⁆

variable (p : Plane k L) (A : LieIdeal k L)

theorem kh : ⁅p.K,p.H⁆ = 0 := by rw [← lie_skew,p.hk,neg_zero]

theorem parts (u : L) : ∃ a b : k, ∃ x ∈ p.X, ∃ y ∈ p.Y, ∃ z ∈ p.Z,
    u = a • p.H + b • p.K + x + y + z ∧ ⁅p.H,u⁆ = y+z ∧ ⁅p.K,u⁆ = x+z ∧ ⁅p.H,⁅p.K,u⁆⁆ = z := by
  obtain ⟨a,b,x,hx,y,hy,z,hz,rfl⟩ := p.cover u
  refine ⟨a,b,x,hx,y,hy,z,hz,rfl,?_⟩
  simp only [lie_add,lie_smul,lie_self,p.hk,kh p,p.hx x hx,p.kx x hx,p.hy y hy,p.ky y hy,p.hz z hz,p.kz z hz,
    smul_zero,zero_add,add_zero,and_self]

theorem diagonal {u : L} (a : ⁅p.H,u⁆ = 0) (b : ⁅p.K,u⁆ = 0) : ∃ r s : k, u = r • p.H + s • p.K := by
  obtain ⟨r,s,x,_,y,_,z,_,e,h,g,f⟩ := parts p u
  rw [b,lie_zero] at f
  rw [a,← f,add_zero] at h
  rw [b,← f,add_zero] at g
  exact ⟨r,s,by rw [e,← f,← g,← h,add_zero,add_zero,add_zero]⟩

theorem act {u x : L} (h : u ∈ A) (e : ⁅u,x⁆ = x) : x ∈ A := by
  rw [← e,← lie_skew]
  exact A.neg_mem (A.lie_mem h)

theorem top (h : p.H ∈ A) (g : p.K ∈ A) : A = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨a,b,x,hx,y,hy,z,hz,rfl⟩ := p.cover u
  have j : x ∈ A := act A g (p.kx x hx)
  have l : y ∈ A := act A h (p.hy y hy)
  have m : z ∈ A := act A h (p.hz z hz)
  exact A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.smul_mem a h) (A.smul_mem b g)) j) l) m

theorem proper (ne : A ≠ ⊤) : p.H ∉ A ∧ p.K ∉ A ∧ p.H+p.K ∉ A := by
  obtain ⟨x,hx,nx⟩ := p.nx
  obtain ⟨y,hy,ny⟩ := p.ny
  obtain ⟨a,ha⟩ := p.dx x hx nx
  obtain ⟨b,hb⟩ := p.dy y hy ny
  have h : p.H ∉ A := by
    intro u
    apply ne (top p A u ?_)
    rw [← hb]; exact A.lie_mem (act A u (p.hy y hy))
  have g : p.K ∉ A := by
    intro u
    apply h
    rw [← ha]; exact A.lie_mem (act A u (p.kx x hx))
  refine ⟨h,g,fun e => h ?_⟩
  rw [← ha]
  exact A.lie_mem (act A e (by rw [add_lie,p.hx x hx,p.kx x hx,zero_add]))

include p in
theorem simple : LieAlgebra.IsSimple k L := by
  constructor
  · intro U
    by_cases h : U = ⊤
    · exact .inr h
    obtain ⟨a,b,c⟩ := proper p U h
    have X (x) (hx : x ∈ p.X) (u : x ∈ U) : x = 0 := by
      by_contra e
      obtain ⟨w,hw⟩ := p.dx x hx e
      exact a (hw ▸ (show ⁅w,x⁆ ∈ U from U.lie_mem u))
    have Y (x) (hx : x ∈ p.Y) (u : x ∈ U) : x = 0 := by
      by_contra e
      obtain ⟨w,hw⟩ := p.dy x hx e
      exact b (hw ▸ (show ⁅w,x⁆ ∈ U from U.lie_mem u))
    left
    apply bot_unique
    intro u hu
    obtain ⟨r,s,x,hx,y,hy,z,hz,e,f,g,t⟩ := parts p u
    have uz : z ∈ U := by rw [← t]; exact U.lie_mem (U.lie_mem hu)
    have z0 : z = 0 := by
      by_contra v
      obtain ⟨w,hw⟩ := p.dz z hz v
      exact c (hw ▸ (show ⁅w,z⁆ ∈ U from U.lie_mem uz))
    rw [z0,add_zero] at f g
    have xx := X x hx (by rw [← g]; exact U.lie_mem hu)
    have yy := Y y hy (by rw [← f]; exact U.lie_mem hu)
    rw [z0,xx,yy,add_zero,add_zero,add_zero] at e
    obtain ⟨m,hm,nm⟩ := p.nx
    obtain ⟨n,hn,nn⟩ := p.ny
    have v (w : L) : ⁅u,w⁆ ∈ U := by rw [← lie_skew]; exact U.neg_mem (U.lie_mem hu)
    have sm := v m
    have rn := v n
    rw [e,add_lie,smul_lie,smul_lie,p.hx m hm,p.kx m hm,smul_zero,zero_add] at sm
    rw [e,add_lie,smul_lie,smul_lie,p.hy n hn,p.ky n hn,smul_zero,add_zero] at rn
    have r0 := (smul_eq_zero.mp (Y _ (p.Y.smul_mem r hn) rn)).resolve_right nn
    have s0 := (smul_eq_zero.mp (X _ (p.X.smul_mem s hm) sm)).resolve_right nm
    rw [e,r0,s0,zero_smul,zero_smul,zero_add]
    exact LieSubmodule.zero_mem _
  intro ab
  obtain ⟨x,hx,nx⟩ := p.nx
  exact nx ((p.kx x hx).symm.trans (ab.trivial _ _))

theorem idem (u : L) : ⁅p.H,⁅p.H,u⁆⁆ = ⁅p.H,u⁆ ∧ ⁅p.K,⁅p.K,u⁆⁆ = ⁅p.K,u⁆ := by
  obtain ⟨_,_,x,hx,y,hy,z,hz,_,e,f,_⟩ := parts p u
  rw [e,f,lie_add,lie_add,p.hy y hy,p.hz z hz,p.kx x hx,p.kz z hz]
  exact ⟨rfl,rfl⟩

theorem independent {a b : k} (h : a • p.H + b • p.K = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨x,hx,nx⟩ := p.nx
  obtain ⟨y,hy,ny⟩ := p.ny
  have t := congrArg (fun z : L => ⁅z,x⁆) h
  have u := congrArg (fun z : L => ⁅z,y⁆) h
  rw [add_lie,smul_lie,smul_lie,p.hx x hx,p.kx x hx,smul_zero,zero_add,zero_lie] at t
  rw [add_lie,smul_lie,smul_lie,p.hy y hy,p.ky y hy,smul_zero,add_zero,zero_lie] at u
  exact ⟨(smul_eq_zero.mp u).resolve_right ny,(smul_eq_zero.mp t).resolve_right nx⟩

end LieCharTwo.PlaneModel
