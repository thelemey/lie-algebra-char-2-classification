import LieCharTwo.ExtensionSquare
import LieCharTwo.TorusFrame
import LieCharTwo.CubicCriterion

namespace LieCharTwo.ExtensionFrame

open Module LinearMap ExtensionAction ExtensionSquare TorusChart SparsePairs CubicCriterion

variable {k E : Type*} [Field k] [CharP k 2] [LieRing E] [LieAlgebra k E] (S : LieIdeal k E)

variable (b : Basis Idx k E) (h : TorusFrame.Action b)
  (p : Witness S (tor b 2)) (closed : ∀ x y : E, ⁅x,y⁆ ∈ S)

include p in
theorem independent : LinearIndependent k (fun j => act S (tor b j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e
  simp only [← map_smul,← map_sum] at e
  have g := ExtensionSquare.injective S p (e.trans (map_zero _).symm)
  exact Fintype.linearIndependent_iff.mp (b.linearIndependent.comp Sum.inl Sum.inl_injective) c g

noncomputable def frame (p : Witness S (tor b 2)) (h : TorusFrame.Action b) : Frame k S 3 where
  op i := act S (tor b i)
  inside i := inside S p _
  independent := independent S b p
  commute i j x := by
    apply Subtype.ext
    change ⁅tor b i,⁅tor b j,(x : E)⁆⁆ = ⁅tor b j,⁅tor b i,(x : E)⁆⁆
    rw [leibniz_lie,h.co,zero_lie,zero_add]
  idem i x := by
    apply Subtype.ext
    have e := (TorusFrame.frame b h).idem i x
    change ad k E (tor b i) (ad k E (tor b i) (x : E)) = ad k E (tor b i) (x : E) at e
    simp only [ad_apply] at e
    exact e

theorem self : (frame S b p h).SelfCentralizing := by
  intro D m
  have a : D ∈ range (act S) := by rw [← ExtensionSquare.image S p]; exact m.1
  obtain ⟨x,rfl⟩ := a
  have u : x ∈ (TorusFrame.frame b h).H := by
    intro i
    have e := m.2 i
    change ⁅act S (tor b i),act S x⁆ = 0 at e
    rw [ExtensionAction.bracket] at e
    have t := ExtensionSquare.injective S p (e.trans (map_zero _).symm)
    change ad k E (tor b i) x = scalar k 0 • x
    rw [ad_apply,t,map_zero,zero_smul]
  rw [TorusFrame.H] at u
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp u
  rw [← e,map_sum]
  exact Submodule.sum_mem _ (fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem weight (a : Index 3) (x : S) :
    x ∈ (frame S b p h).X a ↔ (x : E) ∈ (TorusFrame.frame b h).X a := by
  constructor
  · intro hx i
    change ad k E (tor b i) x = scalar k (a i) • (x : E)
    rw [ad_apply]
    exact congrArg Subtype.val (hx i)
  intro hx i
  apply Subtype.ext
  have u := hx i
  change ad k E (tor b i) x = scalar k (a i) • (x : E) at u
  rw [ad_apply] at u
  exact u

include closed in
theorem member {a : Index 3} (ha : a ≠ 0) : (TorusFrame.frame b h).X a ≤ S.toSubmodule := by
  obtain ⟨l,rfl⟩ := (TorusFrame.labels a).resolve_left ha
  rw [TorusFrame.X,space]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,z⟩ := (show ∀ l : A, ∃ i, bit l i = true by decide +kernel) l
  have g := h.act l j i
  rw [ite_eq_left z] at g
  rw [← g]
  exact closed _ _

include closed in
theorem full [FiniteDimensional k E] : (frame S b p h).Full 8 := by
  refine ⟨by decide,fun a ha => ?_⟩
  have eq : ((frame S b p h).X a).map S.toSubmodule.subtype = (TorusFrame.frame b h).X a := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (weight S b h p a y).mp hy
    intro hx
    let y : S := ⟨x,member S b h closed ha hx⟩
    exact ⟨y,(weight S b h p a y).mpr hx,rfl⟩
  have r := (((frame S b p h).X a).equivMapOfInjective S.toSubmodule.subtype
    S.toSubmodule.subtype_injective).finrank_eq
  rw [eq] at r
  exact r.trans ((TorusFrame.full b h).2 a ha)

include closed in
theorem pairs (g : Tests b) : ∀ a d, a ≠ 0 → d ≠ 0 → a ≠ d →
    RegularPair ((frame S b p h).X a) ((frame S b p h).X d) := by
  intro a d ha hd ne x hx nx
  have t : RegularPair ((TorusFrame.frame b h).X a) ((TorusFrame.frame b h).X d) := by
    obtain ⟨i,rfl⟩ := (TorusFrame.labels a).resolve_left ha
    obtain ⟨j,rfl⟩ := (TorusFrame.labels d).resolve_left hd
    rw [TorusFrame.X,TorusFrame.X]
    exact TorusChart.check b g i j (fun e => ne (congrArg TorusFrame.label e))
  obtain ⟨y,hy,c,nc,eq⟩ := t _ ((weight S b h p _ x).mp hx) (fun u => nx (Subtype.ext u))
  exact ⟨⟨y,member S b h closed ha hy⟩,(weight S b h p _ _).mpr hy,c,nc,
    fun v hv => Subtype.ext (eq _ ((weight S b h p _ v).mp hv))⟩

end LieCharTwo.ExtensionFrame
