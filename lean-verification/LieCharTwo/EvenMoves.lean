import LieCharTwo.EvenSquare
import LieCharTwo.OddInvolutions

namespace LieCharTwo.EvenMoves

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a : Index n} {r : Index n → k} {t x y : L} (h : Special T i r t)
  (u : J r) (ha : r a = 1)

open EvenShift

structure Dual (T : Frame k L n) (i : Index n) (r : Index n → k) (t : L) where
  s : J r → L
  x : J r → L
  high : ∀ j, s j ∈ GlobalStab.line T i j.val
  low : ∀ j, x j ∈ T.X j.val
  eq : ∀ j, ⁅s j,x j⁆ = t

include h in
theorem choose : Nonempty (Dual T i r t) := by
  choose s a x b e using EvenCentral.dual h
  exact ⟨s,x,a,b,e⟩

variable (b : Dual T i r t) (v w : J r)

include h in
theorem thin : b.s u ∈ K T u.val := by
  obtain ⟨j,nj,ej⟩ := u
  obtain ⟨U,l,w,B,Z,g,_,⟨d⟩⟩ := h.sections j j
  subst j
  have n : l ≠ 0 := fun q => nj (by rw [q,map_zero])
  have e := b.high ⟨U l,nj,ej⟩
  have m := (GlobalStab.line_map d n ej).sub e
  apply ((GlobalThin.maps d n).test m).mpr
  obtain ⟨c,s⟩ := Submodule.mem_span_singleton.mp (((GlobalStab.line_map d n ej).test m).mp e)
  obtain ⟨x,y,t,q⟩ := d.layers.mark l n ((d.parity l).trans ej)
  rw [← s,q,mem_ker,map_smul,d.layers.data.nil,smul_zero]

include h ha in
theorem image (m : y ∈ K T a) : ⁅b.s u,⁅b.x v,y⁆⁆ ∈ K T (u.val+v.val+a) := by
  rw [add_assoc]
  exact EvenShift.high h u (EvenShift.add h v ha) (b.high u) (T.bracket_mem (b.low v) (GlobalThin.sub _ _ m))

include h in
theorem closed (m : y ∈ M T r) : ⁅b.s u,⁅b.x v,y⁆⁆ ∈ M T r := by
  refine EvenShift.all (P := fun z => ⁅b.s u,⁅b.x v,z⁆⁆ ∈ M T r) m (by simp) ?_ ?_
  · intro a b s t; rw [lie_add,lie_add]; exact Submodule.add_mem _ s t
  intro j hj z hz
  exact EvenShift.sub T (a := u.val+v.val+j) (by rw [add_assoc]; exact EvenShift.add h u (EvenShift.add h v hj))
    (image h u hj b v hz)

noncomputable def D (h : Special T i r t) (b : Dual T i r t) (u v : J r) : End k (M T r) :=
  ((LieAlgebra.ad k L (b.s u)).comp (LieAlgebra.ad k L (b.x v))).restrict
    (fun _ m => closed h u b v m)

theorem formula (z : M T r) : (D h b u v z : L) = ⁅⁅b.s u,b.x v⁆,(z : L)⁆ := by
  change ⁅b.s u,⁅b.x v,(z : L)⁆⁆ = _
  have g : ⁅b.s u,(z : L)⁆ = 0 := by
    refine EvenShift.all (P := fun y => ⁅b.s u,y⁆ = 0) z.property (by simp) ?_ ?_
    · intro a b s t; rw [lie_add,s,t,add_zero]
    exact fun j hj _ m => kill h u hj (b.high u) m
  rw [leibniz_lie,g,lie_zero,add_zero]

theorem diag : D h b u u = 1 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [formula,b.eq]
  exact EvenShift.act h z.property

include h ha in
theorem reduce (m : x ∈ T.X a) : ⁅b.s u,⁅b.x v,⁅b.s v,x⁆⁆⁆ = ⁅b.s u,x⁆ := by
  have e := leibniz_lie (b.s v) (b.x v) x
  rw [b.eq,h.act _ _ m,ha,one_smul] at e
  have g := kill h u (EvenShift.add h v (EvenShift.add h v ha)) (b.high u)
    (EvenShift.high h v (EvenShift.add h v ha) (b.high v) (T.bracket_mem (b.low v) m))
  rw [e,lie_add,add_comm,← eq_neg_iff_add_eq_zero,← neg_one_smul k,PencilTable.minus,one_smul] at g
  exact g

theorem comp : D h b u v * D h b v w = D h b u w := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  refine EvenShift.all (P := fun x => ⁅b.s u,⁅b.x v,⁅b.s v,⁅b.x w,x⁆⁆⁆⁆ = ⁅b.s u,⁅b.x w,x⁆⁆)
    z.property (by simp) ?_ ?_
  · intro a b s t; simp only [lie_add,s,t]
  intro j hj x m
  exact reduce h u (EvenShift.add h w hj) b v (T.bracket_mem (b.low w) (GlobalThin.sub _ _ m))

theorem square : ∃ c : k, D h b u v * D h b u v = c • (1 : End k (M T r)) := by
  rcases EvenCentral.mixed h u.property.1 v.property.1 u.property.2 v.property.2
    (thin h u b) (b.low v) with e|e
  · obtain rfl : u = v := Subtype.ext e.1
    exact ⟨1,by rw [diag,mul_one,one_smul]⟩
  let w : J r := ⟨u.val+v.val,SectionWeights.nz e.1,by rw [h.add,u.property.2,v.property.2,zero_add]⟩
  obtain ⟨c,g⟩ := EvenSquare.common h w e.2
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (D h b u v (D h b u v z) : L) = _
  rw [formula,formula,g _ z.property]
  rfl

theorem normalize [IsAlgClosed k] : ∃ c : J r → k, (∀ j, c j ≠ 0) ∧ c u = 1 ∧
    (∀ j, (c j • D h b j u)*(c j • D h b j u) = 1) ∧
    ∀ j l, (c j • D h b j u)*(c l • D h b l u) = (c l • D h b l u)*(c j • D h b j u) := by
  letI := EvenShift.positive h
  exact OddInvolutions.normalize _ (fun j => diag h j b) (fun j v w => comp h j b v w)
    (fun j v => square h j b v) u

end LieCharTwo.EvenMoves
