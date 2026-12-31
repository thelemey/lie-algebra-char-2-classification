import LieCharTwo.SectionWeights

namespace LieCharTwo.SectionCut

open Module LinearMap FanoDirections SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  (T : Frame k L n) (U : I →+ Index n)

def H := ⨆ i, J T (U i)

noncomputable def W (a : I) := if a = 0 then H T U else T.X (U a)

theorem origin : W T U 0 = H T U := if_pos rfl

theorem root {a : I} (h : a ≠ 0) : W T U a = T.X (U a) := if_neg h

theorem tor : H T U ≤ T.H := iSup_le fun i => SectionWeights.sub T (U i)

theorem sector (a : I) : W T U a ≤ T.X (U a) := by
  by_cases e : a = 0
  · rw [e,origin,map_zero]; exact tor T U
  rw [root T U e]

theorem supported (a b : I) {x y : L} (m : x ∈ W T U a) (l : y ∈ W T U b) :
    ⁅x,y⁆ ∈ W T U (a+b) := by
  have v := sector T U a m
  have w := sector T U b l
  by_cases e : a+b = 0
  · rw [e,origin]
    have r := add_right_cancel (e.trans (SectionWeights.twice b).symm)
    subst b
    exact le_iSup (fun i => J T (U i)) a (SectionWeights.mem v w)
  rw [root T U e,map_add]
  exact T.bracket_mem v w

noncomputable def space : Submodule k L := ⨆ a, W T U a

theorem part (a : I) : W T U a ≤ space T U := le_iSup (W T U) a

noncomputable def alg : LieSubalgebra k L := { space T U with
  lie_mem' := by
    intro x y m l
    refine Submodule.iSup_induction (W T U) (motive := fun v => ⁅v,y⁆ ∈ space T U)
      m ?_ (by simp) (by intro a b u v; rw [add_lie]; exact Submodule.add_mem _ u v)
    intro a v hv
    refine Submodule.iSup_induction (W T U) (motive := fun w => ⁅v,w⁆ ∈ space T U)
      l ?_ (by simp) (by intro a b u v; rw [lie_add]; exact Submodule.add_mem _ u v)
    intro b w hw
    exact part T U _ (supported T U a b hv hw) }

variable {T} (p : Data T)

def Z : Submodule k L := H T U ⊓ ⨅ a, ker (p.χ (U a))

theorem vanish {x y : L} (m : x ∈ Z U p) (l : y ∈ space T U) : ⁅x,y⁆ = 0 := by
  refine Submodule.iSup_induction (W T U) (motive := fun v => ⁅x,v⁆ = 0) l ?_
    (lie_zero _) (by intro a b f g; rw [lie_add,f,g,zero_add])
  intro a v hv
  have e : p.χ (U a) x = 0 := by
      have w := m.2
      change x ∈ ⨅ b, ker (p.χ (U b)) at w
      rw [Submodule.mem_iInf] at w
      exact w a
  rw [p.act x (tor T U m.1) _ _ (sector T U a hv),e,zero_smul]

noncomputable def ideal : LieIdeal k (alg T U) := { (Z U p).comap (alg T U).toSubmodule.subtype with
  lie_mem := by
    intro x y hy
    change ⁅(x : L),(y : L)⁆ ∈ Z U p
    rw [← lie_skew,vanish U p (x := (y : L)) (y := (x : L)) hy x.property,neg_zero]
    exact Submodule.zero_mem _ }

variable {Q : Type*} [LieRing Q] [LieAlgebra k Q]

structure Image (f : L →ₗ[k] Q) : Prop where
  onto : ∀ q, ∃ x ∈ space T U, f x = q
  lie : ∀ x ∈ space T U, ∀ y ∈ space T U, f ⁅x,y⁆ = ⁅f x,f y⁆
  kill : ∀ x ∈ space T U, f x = 0 ↔ x ∈ Z U p

theorem project : ∃ f : L →ₗ[k] ((alg T U) ⧸ ideal U p), Image U p f := by
  let R := ideal U p
  obtain ⟨f,e⟩ := LinearMap.exists_extend (p := (alg T U).toSubmodule) R.mkQ.toLinearMap
  have en (x : alg T U) : f x = R.mkQ x := DFunLike.congr_fun e x
  refine ⟨f,?_,?_,?_⟩
  · intro q
    obtain ⟨x,hx⟩ := R.toSubmodule.mkQ_surjective q
    exact ⟨x,x.property,(en x).trans hx⟩
  · intro x hx y hy
    rw [en ⟨x,hx⟩,en ⟨y,hy⟩,← LieHom.map_lie]
    exact en ⁅(⟨x,hx⟩ : alg T U),(⟨y,hy⟩ : alg T U)⁆
  intro x hx
  rw [en ⟨x,hx⟩]
  exact Submodule.Quotient.mk_eq_zero R.toSubmodule

end LieCharTwo.SectionCut
