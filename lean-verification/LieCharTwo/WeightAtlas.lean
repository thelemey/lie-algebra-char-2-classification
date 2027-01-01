import LieCharTwo.WeightPaths
import LieCharTwo.OddTransport

namespace LieCharTwo.WeightAtlas

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a : Index n} {r : Index n → k} {t x y : L} (h : Special T i r t)
  (u : J r) (ha : r a = 1)

open EvenShift EvenMoves

open scoped Classical

open WeightReturn WeightPaths

variable (b : Dual T i r t) (w : J r) (c : J r → k) (m : Normal h b w c)

include h in
theorem pair : ∃ v w : J r, v.val ≠ w.val := by
  obtain ⟨U,_,_,_,_,_,_,⟨d⟩⟩ := h.sections i i
  obtain ⟨v,w,z⟩ := OddTransport.pair d.G d.layers
  exact ⟨⟨U v.val,SectionImage.nz U d.inj v.property.1,(d.parity _).symm.trans v.property.2⟩,
    ⟨U w.val,SectionImage.nz U d.inj w.property.1,(d.parity _).symm.trans w.property.2⟩,d.inj.ne z⟩

include h in
theorem path {a : Index n} (e : r a = 0) : ∃ l : List (J r), WordShift.step (offset w) l = a := by
  by_cases z : a = w.val
  · obtain ⟨v,u,g⟩ := pair h
    obtain ⟨j,n⟩ : ∃ j : J r, j.val ≠ w.val := by
      by_cases q : v.val = w.val
      · exact ⟨u,fun l => g (q.trans l.symm)⟩
      exact ⟨v,q⟩
    let l : J r := ⟨j.val+w.val,SectionWeights.nz n,by rw [h.add,j.property.2,w.property.2,zero_add]⟩
    refine ⟨[j,l],?_⟩
    simp only [WordShift.step,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change j.val+w.val+(j.val+w.val+w.val) = a
    rw [SectionWeights.back,z]
  let j : J r := ⟨a+w.val,SectionWeights.nz z,by rw [h.add,e,w.property.2,zero_add]⟩
  refine ⟨[j],?_⟩
  simp only [WordShift.step,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change a+w.val+w.val = a
  rw [add_assoc,SectionWeights.twice,add_zero]

noncomputable def route (h : Special T i r t) (w : J r) (a : Index n) : List (J r) :=
  if g : r a = 1 then Classical.choose (path h w (a := a+i)
    (by rw [h.add,g,h.axis,PencilElimination.twice (k := k)])) else []

include ha in
theorem spec : WordShift.step (offset w) (route h w a) = a+i := by
  rw [route,dif_pos ha]
  exact Classical.choose_spec (path h w (a := a+i)
    (by rw [h.add,ha,h.axis,PencilElimination.twice (k := k)]))

noncomputable def Z (h : Special T i r t) (b : Dual T i r t) (w : J r) (c : J r → k) (a : Index n) :=
  (M T r).subtype.comp ((walk h b w c (route h w a)).comp (W T r i).subtype)

include ha in
theorem positive (z : W T r i) : Z h b w c a z ∈ K T a := by
  have g := WordShift.shift (fun j => c j • D h b j w) (offset w) (W T r)
    (fun j => move h b j w c) (route h w a) i z.val z.property
  rw [spec h ha w,add_assoc,SectionWeights.twice,add_zero] at g
  exact (WeightReturn.mem ha _).mp g

include m in
theorem inj (a : Index n) : Function.Injective (Z h b w c a) := by
  intro x y g
  let F := walk h b w c (route h w a)
  have e : F (F x.val) = F (F y.val) := congrArg F (Subtype.ext g : F x.val = F y.val)
  have f : F * F = 1 := WordShift.involution _ m.2.2.1 m.2.2.2 _
  change (F * F) x.val = (F * F) y.val at e
  rw [f] at e
  exact Subtype.ext e

include m ha in
theorem onto : range (Z h b w c a) = K T a := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z,rfl⟩; exact positive h ha b w c z
  rw [LinearMap.finrank_range_of_inj (inj h b w c m a),WeightReturn.dim h h.axis,
    (GlobalDimensions.odd h a ha).2]

noncomputable def V (a : Index n) := (LieAlgebra.ad k L (b.x w)).comp (Z h b w c (w.val+a))

include ha in
theorem negative (z : W T r i) : V h b w c a z ∈ T.X a := by
  have g := T.bracket_mem (b.low w)
    (GlobalThin.sub _ _ (positive h (EvenShift.add h w ha) b w c z))
  rw [SectionWeights.back] at g
  exact g

include m ha in
theorem up [IsAlgClosed k] (z : W T r i) :
    ⁅c u • b.s u,V h b w c a z⁆ = Z h b w c (u.val+a) z := by
  have e : WordShift.step (offset w) (u :: route h w (w.val+a)) =
      WordShift.step (offset w) (route h w (u.val+a)) := by
    have q (l : List (J r)) (j' : J r) :
        WordShift.step (offset w) (j' :: l) = offset w j' + WordShift.step (offset w) l := by
      simp only [WordShift.step,List.map_cons,List.sum_cons]
    rw [q,spec h (EvenShift.add h w ha) w,spec h (EvenShift.add h u ha) w,offset,
      add_assoc u.val,add_assoc w.val,SectionWeights.back,add_assoc]
  have g := WeightPaths.independent h b w c m _ _ e z.val z.property
  simp only [walk,WordShift.op,List.map_cons,List.prod_cons] at g
  rw [smul_lie]
  exact congrArg Subtype.val g

end LieCharTwo.WeightAtlas
