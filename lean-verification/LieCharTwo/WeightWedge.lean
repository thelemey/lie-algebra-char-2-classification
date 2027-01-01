import LieCharTwo.WeightOuter
import LieCharTwo.GradedSix

namespace LieCharTwo.WeightWedge

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)
open WeightPair

open WeightOuter
noncomputable def cross (a : Index n) (u v : E) := ⁅q.V a u,q.Z (j.val+a) v⁆

include ha in
theorem against (l : J r) : ⁅q.s l,cross q j a u v⁆ = ⁅q.Z (l.val+a) u,q.Z (j.val+a) v⁆ := by
  have b := EvenShift.add q.h j ha
  have e := EvenShift.kill q.h l b (q.high l) (pos q b v)
  rw [cross,leibniz_lie,e,lie_zero,add_zero,q.up l _ ha]

include ha in
theorem inside : cross q j a u v ∈ GlobalStab.plane T i j.val := by
  have b := EvenShift.add q.h j ha
  have m := T.bracket_mem (q.neg a ha u) (wt q b v)
  rw [add_left_comm,SectionWeights.twice,add_zero] at m
  apply (WeightOuter.test q j m).mpr
  exact (against q j ha u v j).trans (WeightPair.same q b (pos q b u) (pos q b v))

include ha in
theorem coefficient (l m : J r) (e : m.val = l.val+j.val) :
    ⁅q.s l,cross q j a u v⁆ = B q m u v • q.s m := by
  have f := positive q m (EvenShift.add q.h j ha) u v
  rw [show m.val+(j.val+a) = l.val+a by rw [e,add_assoc,SectionWeights.back]] at f
  rw [against q j ha,f]

include ha in
theorem action (w : E) : ⁅cross q j a u v,q.Z a w⁆ =
    q.Z (j.val+a) (B q j v w • u + B q j u w • v) := by
  have e := q.act _ (tor q ha u w) _ _ (wt q (EvenShift.add q.h j ha) v)
  rw [q.sum,van q ha u w,add_zero,WeightPair.eval q j ha u w] at e
  unfold H at e
  rw [cross,lie_lie,positive q j ha,sub_eq_add_neg,lie_skew,lie_smul,
    PencilJacobi.symm (k := k) (q.V a u),q.up j _ ha,e,map_add,map_smul,map_smul]

noncomputable def rho (a : Index n) : GlobalStab.plane T i j.val →ₗ[k] E →ₗ[k] L :=
  LinearMap.mk₂ k (fun y w => ⁅(y : L),q.Z a w⁆)
    (by intros; simp only [Submodule.coe_add,add_lie]) (by intros; simp only [Submodule.coe_smul_of_tower,smul_lie])
    (by intros; simp only [map_add,lie_add]) (by intros; simp only [map_smul,lie_smul])

include ha in
theorem kernel : ker (rho q j a) =
    k ∙ (⟨q.s j,member q j⟩ : GlobalStab.plane T i j.val) := by
  have g : finrank k (GlobalStab.plane T i j.val) = 7 := by
    have e := (GlobalDimensions.even q.h _ j.property.1 j.property.2).1
    rwa [GlobalMember.middle,if_neg j.property.1] at e
  apply GradedSix.kernel (B q j) (nondeg q j) q.dim _ (q.Z (j.val+a))
    (q.inj _) _ g _ (fun e => nz q j (congrArg Subtype.val e))
  · apply LinearMap.ext
    intro w
    exact EvenShift.kill q.h j ha (q.high j) (pos q ha w)
  intro x y
  exact ⟨⟨cross q j a x y,inside q j ha x y⟩,action q j ha x y⟩

include ha in
theorem faithful (m : x ∈ GlobalStab.plane T i j.val) (e : ∀ w, ⁅x,q.Z a w⁆ = 0) :
    ∃ c : k, x = c • q.s j := by
  have z : (⟨x,m⟩ : GlobalStab.plane T i j.val) ∈ ker (rho q j a) := mem_ker.mpr (LinearMap.ext e)
  rw [kernel q j ha] at z
  obtain ⟨c,l⟩ := Submodule.mem_span_singleton.mp z
  exact ⟨c,congrArg Subtype.val l.symm⟩

theorem alternating : (B q j).IsAlt := by
  obtain ⟨l,m,n⟩ := WeightAtlas.pair q.h
  obtain ⟨l,n⟩ : ∃ l : J r, l.val ≠ j.val := by
    by_cases e : l.val = j.val
    · exact ⟨m,fun f => n (e.trans f.symm)⟩
    exact ⟨l,e⟩
  let m : J r := ⟨l.val+j.val,SectionWeights.nz n,by rw [q.h.add,l.property.2,j.property.2,zero_add]⟩
  intro u
  have a := q.h.axis
  have e : j.val = l.val+m.val := (SectionWeights.back l.val j.val).symm
  obtain ⟨c,g⟩ := faithful q m a (inside q m a u u) (by
    intro w
    rw [action q m a,PencilElimination.twice (k := k),map_zero])
  have b := coefficient q m a u u l j e
  rw [g,lie_smul,uu,smul_zero] at b
  exact (smul_eq_zero.mp b.symm).resolve_right (nz q j)

end LieCharTwo.WeightWedge
