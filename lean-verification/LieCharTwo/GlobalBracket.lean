import LieCharTwo.GlobalStep

namespace LieCharTwo.GlobalBracket

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalStep

noncomputable def F (T : Frame k L n) (i : Index n) (r : Index n → k) (s : ℤ) :=
  ⨆ j, piece T i r s j

variable (b : Cover T i r)
include b

theorem anti : Antitone (F T i r) := by
  intro s t e
  apply iSup_le
  intro j
  refine le_trans ?_ (le_iSup (piece T i r s) j)
  intro x m
  have n := GlobalStep.sub _ _ _ _ _ m
  obtain ⟨U,l,w,B,Z,g,_,⟨d⟩⟩ := b j j
  subst j
  apply (GlobalStep.mem d n s).mp
  exact FiveLayers.anti (OddFiltration.laws d.G d.layers) e ((GlobalStep.mem d n t).mpr m)

theorem local_bracket (s t : ℤ) (j l : Index n) {x y : L}
    (m : x ∈ piece T i r s j) (n : y ∈ piece T i r t l) : ⁅x,y⁆ ∈ piece T i r (s+t) (j+l) := by
  obtain ⟨U,w,v,B,Z,g,h,⟨d⟩⟩ := b j l
  subst j; subst l
  have u := GlobalStep.sub _ _ _ _ _ m
  have z := GlobalStep.sub _ _ _ _ _ n
  have e := T.bracket_mem u z
  rw [← map_add] at e ⊢
  apply (GlobalStep.mem d e (s+t)).mp
  rw [d.lie _ (d.sub _ u) _ (d.sub _ z)]
  exact FiveLayers.bracket (OddFiltration.laws d.G d.layers) s t _
    ((GlobalStep.mem d u s).mpr m) _ ((GlobalStep.mem d z t).mpr n)

theorem bracket (s t : ℤ) : OddGlobal.Rel (F T i r s) (F T i r t) (F T i r (s+t)) := by
  intro x m y n
  refine Submodule.iSup_induction (piece T i r s)
    (motive := fun v => ⁅v,y⁆ ∈ F T i r (s+t)) m ?_ (by simp)
      (by intro a b u v; rw [add_lie]; exact Submodule.add_mem _ u v)
  intro j v u
  refine Submodule.iSup_induction (piece T i r t)
    (motive := fun w => ⁅v,w⁆ ∈ F T i r (s+t)) n ?_ (by simp)
      (by intro a b u v; rw [lie_add]; exact Submodule.add_mem _ u v)
  intro l w h
  exact le_iSup (piece T i r (s+t)) (j+l) (local_bracket b s t j l u h)

omit b in
theorem ends (T : Frame k L n) (i : Index n) (r : Index n → k) :
    F T i r (-2) = ⊤ ∧ F T i r 3 = ⊥ := by simp [F,piece,T.span_weights]

end LieCharTwo.GlobalBracket
