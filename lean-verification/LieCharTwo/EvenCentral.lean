import LieCharTwo.GlobalStab
import LieCharTwo.AxisSections

namespace LieCharTwo.EvenCentral

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalMaps GlobalStab GlobalThin


variable {y t : L} (h : AxisSections.Special T i r t)

include h in
theorem tor : d.f t = d.t := by
  have ht : t ∈ T.X (U 0) := by rw [map_zero]; exact h.tor
  apply sub_eq_zero.mp
  apply d.G.sep _ ((d.W 0).sub_mem (GlobalSection.mem d ht) d.layers.data.torus.1)
  intro j
  rw [map_sub,sub_eq_zero,d.parity]
  by_cases z : j = 0
  · subst j
    have e := d.G.add _ (GlobalSection.mem d ht) 0 0
    rw [zero_add,PencilElimination.twice (k := k)] at e
    rw [e,← d.parity,SpecialSizes.zero d.G d.layers.data.torus]
  haveI : Nontrivial (d.W j) := finrank_pos_iff.mp (by rw [d.G.dim j z]; decide : 0 < finrank k (d.W j))
  obtain ⟨v,nv⟩ := exists_ne (0 : d.W j)
  obtain ⟨w,m,e⟩ := GlobalSection.lift d v.property
  have a : d.f w ≠ 0 := fun u => nv (Subtype.ext (e.symm.trans u))
  apply smul_left_injective k a
  dsimp only
  rw [← d.G.act _ (GlobalSection.mem d ht) _ _ (GlobalSection.mem d m),
    ← d.lie _ (d.sub _ ht) _ (d.sub _ m),h.act _ _ m,map_smul]

include d in
theorem local_central (nj : j ≠ 0) (nl : l ≠ 0) (ej : r (U j) = 0) (el : r (U l) = 0)
    (m : x ∈ K T (U j)) (b : y ∈ GlobalStab.line T i (U l)) : ⁅x,y⁆ = 0 := by
  have p := d.layers.data
  have u := (d.parity j).trans ej
  have v := (d.parity l).trans el
  have mx := (GlobalThin.maps d nj).sub m
  have my := (line_map d nl el).sub b
  let X := elem d mx
  have nx : d.N j X = 0 := ((GlobalThin.maps d nj).test mx).mp m
  obtain ⟨z,w,g,e⟩ := d.layers.mark l nl v
  obtain ⟨c,q⟩ := Submodule.mem_span_singleton.mp (((line_map d nl el).test my).mp b)
  rw [e] at q
  have a : d.f y = c • (d.N l z : Q) := congrArg Subtype.val q.symm
  apply GlobalSection.zero d (d.alg.lie_mem (d.sub _ mx) (d.sub _ my))
  rw [d.lie _ (d.sub _ mx) _ (d.sub _ my),a,lie_smul]
  suffices ⁅(X : Q),(d.N l z : Q)⁆ = 0 by
    change c • ⁅(X : Q),(d.N l z : Q)⁆ = 0
    rw [this,smul_zero]
  by_cases e : j = l
  · subst l
    have f := (OddStabilizer.mem d.G p g X).mp (OddStabilizer.contains d.G p g (mem_ker.mpr nx))
    rw [← lie_skew,f,neg_zero]
  have g₁ := d.layers.rule (show j+l = j+l from rfl) X z
  rw [SpecialForms.mixed d.G p ⟨nj,nl,e⟩ u v X nx z,nx,map_zero,LinearMap.zero_apply,zero_add] at g₁
  exact congrArg Subtype.val g₁.symm

include h in
theorem central {u v : Index n} (nu : u ≠ 0) (nv : v ≠ 0) (eu : r u = 0) (ev : r v = 0)
    (m : x ∈ K T u) (b : y ∈ GlobalStab.line T i v) : ⁅x,y⁆ = 0 := by
  obtain ⟨U,j,l,B,Z,g,f,⟨d⟩⟩ := h.sections u v
  subst u; subst v
  exact local_central d (fun w => nu (by rw [w,map_zero])) (fun w => nv (by rw [w,map_zero])) eu ev m b

include h in
theorem mixed {u v : Index n} (nu : u ≠ 0) (nv : v ≠ 0) (eu : r u = 0) (ev : r v = 0)
    (m : x ∈ K T u) (b : y ∈ T.X v) :
    (u = v ∧ ⁅x,y⁆ ∈ k ∙ t) ∨ (u ≠ v ∧ ⁅x,y⁆ ∈ K T (u+v)) := by
  obtain ⟨U,j,l,B,Z,g,f,⟨d⟩⟩ := h.sections u v
  subst u; subst v
  have nj : j ≠ 0 := fun w => nu (by rw [w,map_zero])
  have nl : l ≠ 0 := fun w => nv (by rw [w,map_zero])
  have mx := (GlobalThin.maps d nj).sub m
  have nx := mem_ker.mp (((GlobalThin.maps d nj).test mx).mp m)
  have e := d.lie _ (d.sub _ mx) _ (d.sub _ b)
  have a := d.alg.lie_mem (d.sub _ mx) (d.sub _ b)
  by_cases z : j = l
  · subst l
    refine Or.inl ⟨rfl,Submodule.mem_span_singleton.mpr ⟨PencilTable.form d.W d.G.χ j FanoDirections.a (elem d mx) (elem d b),?_⟩⟩
    have ht : t ∈ d.alg := d.sub 0 (by rw [map_zero]; exact h.tor)
    have w := (SpecialForms.row d.G d.layers.data nj ((d.parity j).trans eu) _ nx).1 (elem d b)
    apply d.eq (d.alg.smul_mem _ ht) a
    rw [map_smul,tor d h,e]
    exact w.symm
  have p : PencilTwist.Pair j l := ⟨nj,nl,z⟩
  have q := SpecialForms.mixed d.G d.layers.data p ((d.parity j).trans eu)
    ((d.parity l).trans ev) _ nx (elem d b)
  refine Or.inr ⟨fun w => z (d.inj w),?_⟩
  rw [← map_add]
  exact (GlobalMaps.member d (GlobalThin.maps d (PencilTable.line p rfl).1.2.1) a
    (y := SpecialRanks.mul d.G rfl (elem d mx) (elem d b)) e).mpr q

abbrev J (r : Index n → k) := {u // u ≠ 0 ∧ r u = 0}

include h in
theorem commute (u v w : J r) {z : L} (m : x ∈ K T u.val)
    (b : y ∈ GlobalStab.line T i v.val) (c : z ∈ T.X w.val) : ⁅x,⁅y,z⁆⁆ = 0 := by
  rw [leibniz_lie,central h u.property.1 v.property.1 u.property.2 v.property.2 m b,zero_lie,zero_add]
  rcases mixed h u.property.1 w.property.1 u.property.2 w.property.2 m c with q|q
  · obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp q.2
    rw [← e,lie_smul,← lie_skew,h.act _ _ b.1.1,v.property.2,zero_smul,neg_zero,smul_zero]
  have g : r (u.val+w.val) = 0 := by rw [h.add,u.property.2,w.property.2,zero_add]
  rw [← lie_skew,central h (SectionWeights.nz q.1) v.property.1 g v.property.2 q.2 b,neg_zero]

include h in
theorem dual (u : J r) : ∃ s ∈ GlobalStab.line T i u.val, ∃ z ∈ T.X u.val, ⁅s,z⁆ = t := by
  obtain ⟨v,nv,ev⟩ := u
  obtain ⟨U,j,l,B,Z,g,_,⟨d⟩⟩ := h.sections v v
  subst v
  have nj : j ≠ 0 := fun w => nv (by rw [w,map_zero])
  obtain ⟨z,w,m,e⟩ := d.layers.mark j nj ((d.parity j).trans ev)
  obtain ⟨s,b,f⟩ := GlobalMaps.lift d (line_map d nj ev) (Submodule.mem_span_singleton_self _)
  obtain ⟨x,c,a⟩ := GlobalSection.lift d w.property
  refine ⟨s,b,x,c,d.eq (d.alg.lie_mem (d.sub _ b.1.1) (d.sub _ c)) (d.sub 0 ?_) ?_⟩
  · rw [map_zero]; exact h.tor
  rw [d.lie _ (d.sub _ b.1.1) _ (d.sub _ c),tor d h,f,a,e]
  exact OddLine.dual d.G d.layers.data m

end LieCharTwo.EvenCentral
