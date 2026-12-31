import LieCharTwo.WeightReturn

namespace LieCharTwo.WeightPaths

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a : Index n} {r : Index n → k} {t x y : L} (h : Special T i r t)
  (u : J r) (ha : r a = 1)

open EvenShift EvenMoves

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module k V] (d : WeightSystem.System T i u.val t V)

open WeightReturn

variable (b : Dual T i r t) (v w : J r) (c : J r → k)

theorem central (m : x ∈ K T u.val) : D h b v w * A h u m = A h u m * D h b v w := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (D h b v w (A h u m z) : L) = ⁅x,(D h b v w z : L)⁆
  rw [EvenMoves.formula,EvenMoves.formula,leibniz_lie x,EvenCentral.commute h u v w m (b.high v) (b.low w),
    zero_lie,zero_add]
  rfl

theorem commute (y : V) :
    (c v • D h b v w) * F h u d y = F h u d y * (c v • D h b v w) := by
  unfold F
  rw [smul_mul_assoc,mul_smul_comm,← mul_assoc,central h u b v w d.inside,mul_assoc,
    central h u b v w (d.mem y),mul_assoc]

theorem move (j : Index n) (z : M T r) (e : z ∈ W T r j) :
    (c v • D h b v w) z ∈ W T r (v.val+w.val+j) := by
  by_cases a : r j = 1
  · have g : r (v.val+w.val+j) = 1 := by rw [h.add,h.add,v.property.2,w.property.2,a,zero_add,zero_add]
    rw [LinearMap.smul_apply]
    apply Submodule.smul_mem
    exact (mem g _).mpr (EvenMoves.image h v a b w ((mem a _).mp e))
  rw [W,if_neg a,Submodule.mem_bot] at e
  rw [e,map_zero]
  exact Submodule.zero_mem _

def offset (w v : J r) : Index n := v.val+w.val

def Normal (h : Special T i r t) (b : Dual T i r t) (w : J r) (c : J r → k) :=
  (∀ j, c j ≠ 0) ∧ c w = 1 ∧
  (∀ j, (c j • D h b j w)*(c j • D h b j w) = 1) ∧
  ∀ j l, (c j • D h b j w)*(c l • D h b l w) = (c l • D h b l w)*(c j • D h b j w)

noncomputable def walk (h : Special T i r t) (b : Dual T i r t) (w : J r) (c : J r → k) :=
  WordShift.op (fun j => c j • D h b j w)

variable [IsAlgClosed k] (nrm : Normal h b w c)

include nrm in
theorem independent (p q : List (J r)) (e : WordShift.step (offset w) p = WordShift.step (offset w) q)
    (z : M T r) (m : z ∈ W T r i) : walk h b w c p z = walk h b w c q z := by
  obtain ⟨j,nj,ej⟩ := w
  obtain ⟨U,l,g,B,Z,hj,_,⟨d⟩⟩ := h.sections j j
  have nl : l ≠ 0 := fun f => nj (by rw [← hj,f,map_zero])
  have el : r (U l) = 0 := by rw [hj,ej]
  obtain ⟨V,⟨s⟩⟩ := WeightSystem.make d h nl el
  let u : J r := ⟨U l,SectionImage.nz U d.inj nl,el⟩
  let o : J r := ⟨j,nj,ej⟩
  exact WordShift.independent _ (offset o) nrm.2.2.1 nrm.2.2.2 (W T r) (fun v => move h b v o c)
    (P h u s) (F h u s) (fun _ _ => rfl) (fun v => commute h u s b v o c)
    (WeightReturn.rigid h u s) SectionWeights.twice p q e z m

end LieCharTwo.WeightPaths
