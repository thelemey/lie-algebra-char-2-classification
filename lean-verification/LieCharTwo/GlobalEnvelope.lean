import LieCharTwo.GlobalDimensions

namespace LieCharTwo.GlobalEnvelope

open Module LinearMap AxisSections GlobalBracket

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L} (p : Special T i r t)

def tor (T : Frame k L n) (s : ℤ) := if s ≤ 0 then Submodule.span k (Set.range T.op) else ⊥

noncomputable def E (T : Frame k L n) (i : Index n) (r : Index n → k) (s : ℤ) :=
  tor T s ⊔ (F T i r s).map (ad k L)

variable {s u : ℤ} {A B : LieDerivation k L L}

theorem sub (m : A ∈ tor T s) : A ∈ Submodule.span k (Set.range T.op) := by
  unfold tor at m
  split at m
  · exact m
  rw [Submodule.mem_bot] at m; rw [m]; exact Submodule.zero_mem _

theorem commute (m : A ∈ tor T s) (l : B ∈ tor T u) : ⁅A,B⁆ = 0 := by
  have g := (FrameDimension.central T (sub l)).2
  have v := sub m
  clear m
  induction v using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; exact g j
  | zero => exact zero_lie _
  | add x y _ _ a b => rw [add_lie,a,b,zero_add]
  | smul c x _ a => rw [smul_lie,a,smul_zero]

theorem stable {x : L} (m : A ∈ tor T s) (l : x ∈ F T i r u) : A x ∈ F T i r u := by
  refine Submodule.iSup_induction (GlobalStep.piece T i r u)
    (motive := fun v => A v ∈ F T i r u) l ?_ (by simp)
    (by intro x y g h; rw [map_add]; exact Submodule.add_mem _ g h)
  intro j v h
  apply le_iSup (GlobalStep.piece T i r u) j
  have b := GlobalStep.sub _ _ _ _ _ h
  have t := sub m
  clear m
  induction t using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [b a]; exact Submodule.smul_mem _ _ h
  | zero => rw [LieDerivation.zero_apply]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [LieDerivation.add_apply]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [LieDerivation.smul_apply]; exact Submodule.smul_mem _ _ a

include p

theorem mixed {x : L} (m : A ∈ tor T s) (l : x ∈ F T i r u) :
    ⁅A,ad k L x⁆ ∈ E T i r (s+u) := by
  by_cases a : s ≤ 0
  · rw [bracket_ad]
    exact Submodule.mem_sup_right ⟨_,GlobalBracket.anti p.sections (show s+u ≤ u by omega)
      (stable m l),rfl⟩
  rw [tor,if_neg a,Submodule.mem_bot] at m
  rw [m,zero_lie]; exact Submodule.zero_mem _

theorem bracket (s u : ℤ) : OddGlobal.Rel (E T i r s) (E T i r u) (E T i r (s+u)) := by
  intro X a Y b
  obtain ⟨D,m,_,⟨x,g,rfl⟩,rfl⟩ := Submodule.mem_sup.mp a
  obtain ⟨B,h,_,⟨y,v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp b
  rw [add_lie,lie_add,lie_add,commute m h,zero_add]
  refine Submodule.add_mem _ (mixed p m v) (Submodule.add_mem _ ?_ ?_)
  · rw [← lie_skew,add_comm s]
    exact Submodule.neg_mem _ (mixed p h g)
  rw [bracket_ad,ad_apply]
  exact Submodule.mem_sup_right ⟨_,GlobalBracket.bracket p.sections _ _ _ g _ v,rfl⟩

theorem anti : Antitone (E T i r) := by
  intro s u h
  apply sup_le_sup _ (Submodule.map_mono (GlobalBracket.anti p.sections h))
  unfold tor; split_ifs <;> first | exact bot_le | exact le_rfl | omega

theorem ends : E T i r (-2) = (envelope k L).toSubmodule ∧ E T i r 3 = ⊥ := by
  simp [E,tor,(GlobalBracket.ends T i r).1,(GlobalBracket.ends T i r).2,FrameDimension.total T p.self]

end LieCharTwo.GlobalEnvelope
