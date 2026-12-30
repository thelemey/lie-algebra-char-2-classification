import LieCharTwo.ExtensionFrame

namespace LieCharTwo.ExtensionDerived

open Module LinearMap ExtensionAction ExtensionSquare TorusChart SparsePairs

variable {k E : Type*} [Field k] [CharP k 2] [LieRing E] [LieAlgebra k E] (S : LieIdeal k E)

structure Generators (b : Basis Idx k E) : Prop where
  first : ∃ c : k, ⁅root b 1 0,root b 1 1⁆ = tor b 0 + c • tor b 2
  second : ∃ c : k, ⁅root b 0 0,root b 0 1⁆ = tor b 1 + c • tor b 2

variable (b : Basis Idx k E) (h : TorusFrame.Action b) (g : Generators b)

include h g in
theorem generate (V : Submodule k E) (z : tor b 2 ∈ V) (t : ∀ x y : E, ⁅x,y⁆ ∈ V) :
    V = ⊤ := by
  obtain ⟨c,e⟩ := g.first
  obtain ⟨d,r⟩ := g.second
  have a : tor b 0 ∈ V := by
    have u := V.sub_mem (t (root b 1 0) (root b 1 1)) (V.smul_mem c z)
    rwa [e,add_sub_cancel_right] at u
  have y : tor b 1 ∈ V := by
    have u := V.sub_mem (t (root b 0 0) (root b 0 1)) (V.smul_mem d z)
    rwa [r,add_sub_cancel_right] at u
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases i with j | ⟨l,j⟩
  · fin_cases j
    · exact a
    · exact y
    exact z
  obtain ⟨i,w⟩ := (show ∀ l : A, ∃ i, bit l i = true by decide +kernel) l
  have f := h.act l j i
  rw [ite_eq_left w] at f
  change root b l j ∈ V
  rw [← f]
  exact t _ _

include h g in
theorem split (closed : ∀ x y : E, ⁅x,y⁆ ∈ S) :
    ∀ x : E, ∃ y : S, ∃ c : k, (y : E) + c • tor b 2 = x := by
  have t := generate b h g (S.toSubmodule ⊔ k ∙ tor b 2)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    (fun x y => Submodule.mem_sup_left (closed x y))
  intro x
  have u : x ∈ S.toSubmodule ⊔ k ∙ tor b 2 := by rw [t]; trivial
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp u
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨⟨y,hy⟩,c,e⟩

variable (p : Witness S (tor b 2))

include p h g in
theorem perfect : ⁅(⊤ : LieIdeal k S),(⊤ : LieIdeal k S)⁆ = ⊤ := by
  let D := ⁅(⊤ : LieIdeal k S),(⊤ : LieIdeal k S)⁆
  let V := D.toSubmodule.map S.toSubmodule.subtype
  have t (x y : S) : ⁅(x : E),(y : E)⁆ ∈ V :=
    ⟨⁅x,y⁆,(LieSubmodule.lie_le_iff _ _ _).mp le_rfl x trivial y trivial,rfl⟩
  obtain ⟨f,hf,sq⟩ := p.new
  have a (x : S) : ⁅tor b 2,(x : E)⁆ ∈ V := by
    rw [sq]
    exact t ⟨f,hf⟩ ⟨⁅f,(x : E)⁆,S.lie_mem x.property⟩
  have all (x y : E) : ⁅x,y⁆ ∈ V := by
    obtain ⟨u,c,rfl⟩ := p.decompose x
    obtain ⟨w,d,rfl⟩ := p.decompose y
    simp only [add_lie,lie_add,smul_lie,lie_smul,lie_self,smul_zero,add_zero]
    rw [← lie_skew (u : E) (tor b 2)]
    exact V.add_mem (V.add_mem (t u w) (V.smul_mem _ (V.neg_mem (a u)))) (V.smul_mem _ (a w))
  have top := generate b h g (V ⊔ k ∙ tor b 2)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    (fun x y => Submodule.mem_sup_left (all x y))
  apply top_unique
  intro x _
  have mem : (x : E) ∈ V ⊔ k ∙ tor b 2 := by rw [top]; trivial
  obtain ⟨y,⟨v,hv,rfl⟩,w,m,e⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
  change (v : E) + c • tor b 2 = (x : E) at e
  have u := S.sub_mem x.property v.property
  rw [← e,add_sub_cancel_left] at u
  have z : c = 0 := by
    by_contra n
    exact p.outer ((S.toSubmodule.smul_mem_iff n).mp u)
  rw [z,zero_smul,add_zero] at e
  exact (show v = x from Subtype.ext e) ▸ hv

end LieCharTwo.ExtensionDerived
