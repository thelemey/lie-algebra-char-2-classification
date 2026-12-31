import LieCharTwo.GlobalMember

namespace LieCharTwo.GlobalStep

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalMember GlobalThin

omit [CharP k 2] [FiniteDimensional k L] in
theorem first {S O A B : Submodule k L} (c : Disjoint S O) (f : A ≤ S) (g : B ≤ O)
    (m : x ∈ S) : x ∈ A ⊔ B ↔ x ∈ A := by
  constructor
  · intro l
    obtain ⟨y,a,z,b,e⟩ := Submodule.mem_sup.mp l
    have t : z ∈ S := by simpa only [← e,add_sub_cancel_left] using S.sub_mem m (f a)
    rw [Submodule.disjoint_def.mp c _ t (g b),add_zero] at e
    exact e ▸ a
  exact Submodule.mem_sup_left

omit [CharP k 2] [FiniteDimensional k L] in
theorem second {S O A B : Submodule k L} (c : Disjoint S O) (f : A ≤ S) (g : B ≤ O)
    (m : x ∈ O) : x ∈ A ⊔ B ↔ x ∈ B := by rw [sup_comm]; exact first c.symm g f m

open scoped Classical

noncomputable def piece (T : Frame k L n) (i : Index n) (r : Index n → k) (s : ℤ) (j : Index n) : Submodule k L :=
  if s ≤ -2 then T.X j else if s = -1 then (if r j = 0 then middle T i j else T.X j)
  else if s = 0 then (if r j = 0 then middle T i j else K T j)
  else if s = 1 then (if r j = 0 then high T i j else K T j)
  else if s = 2 then (if r j = 0 then high T i j else ⊥) else ⊥

theorem sub (T : Frame k L n) (i : Index n) (r : Index n → k) (s : ℤ) (j : Index n) :
    piece T i r s j ≤ T.X j := by
  have b : middle T i j ≤ T.X j := by unfold middle; split; exact le_rfl; exact inf_le_left
  have a : high T i j ≤ T.X j := by unfold high; split; exact bot_le; exact inf_le_left.trans inf_le_left
  unfold piece
  split_ifs <;> first | exact a | exact b | exact le_rfl | exact bot_le | exact GlobalThin.sub _ _

noncomputable def localF := FiveLayers.F (SpecialSizes.eig d.t (1 : k)) (Y d.G a d.t d.s)
  (M d.G d.N d.t) (OddLayers.U d.G d.t d.s)

theorem mem (m : x ∈ T.X (U j)) (s : ℤ) :
    d.f x ∈ localF d s ↔ x ∈ piece T i r s (U j) := by
  have l := OddFiltration.laws d.G d.layers
  have a := l.co.disjoint
  have b := l.uy.trans l.ys
  have g := eig d m
  have t : d.f x = 0 ↔ x = 0 := ⟨GlobalSection.zero d (d.sub _ m),fun e => by rw [e,map_zero]⟩
  unfold piece localF FiveLayers.F
  by_cases z : r (U j) = 0
  · rw [z] at g
    simp only [if_pos z]
    split_ifs
    · exact iff_of_true trivial m
    · exact (first a l.ys le_rfl g).trans (mid d m z)
    · exact (first a l.ys l.mo g).trans (mid d m z)
    · exact (second a.symm l.mo b g).trans (GlobalMember.top d m z)
    · exact GlobalMember.top d m z
    simpa only [Submodule.mem_bot] using t
  have e := (SpecialSizes.values d.G d.layers.data.torus j).resolve_left
    (fun q => z ((d.parity j).symm.trans q))
  have w := (d.parity j).symm.trans e
  rw [w] at g
  simp only [if_neg z]
  split_ifs
  · exact iff_of_true trivial m
  · exact iff_of_true (Submodule.mem_sup_right g) m
  · exact (second a l.ys l.mo g).trans (GlobalMember.odd d m w)
  · exact (first a.symm l.mo b g).trans (GlobalMember.odd d m w)
  · rw [Submodule.mem_bot,← t]
    exact ⟨fun q => Submodule.disjoint_def.mp a _ (b q) g,fun q => q.symm ▸ Submodule.zero_mem _⟩
  exact t

end LieCharTwo.GlobalStep
