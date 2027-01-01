import LieCharTwo.GlobalStab
import LieCharTwo.OddFiltration

namespace LieCharTwo.GlobalMember

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalMaps GlobalStab GlobalThin

def middle (T : Frame k L n) (i j : Index n) : Submodule k L :=
  if j = 0 then T.X j else plane T i j

def high (T : Frame k L n) (i j : Index n) : Submodule k L :=
  if j = 0 then ⊥ else line T i j

theorem block (P : I → Prop) (A : ∀ j, Submodule k (d.W j))
    (m : x ∈ T.X (U j)) (b : P j) :
    d.f x ∈ WeightBlocks.block A P ↔ elem d m ∈ A j := by
  constructor
  · intro l
    have e : WeightBlocks.proj d.layers.internal j (d.f x) = elem d m :=
      Subtype.ext (WeightBlocks.self d.layers.internal (GlobalSection.mem d m))
    rw [← e]
    exact (WeightBlocks.member d.layers.internal l j).1
  exact fun l => WeightBlocks.inside b _ l

theorem mid (m : x ∈ T.X (U j)) (e : r (U j) = 0) :
    d.f x ∈ OddLayers.Y d.G a d.t d.s ↔ x ∈ middle T i (U j) := by
  rw [OddLayers.Y,block d (fun l => d.G.χ l d.t = 0) _ m ((d.parity j).trans e),middle]
  by_cases z : j = 0
  · subst j
    rw [if_pos (map_zero U)]
    exact iff_of_true (OddLayers.diagonal d.G d.layers _) m
  rw [if_neg (SectionImage.nz U d.inj z)]
  exact ((plane_map d z e).test m).symm

theorem top (m : x ∈ T.X (U j)) (e : r (U j) = 0) :
    d.f x ∈ OddLayers.U d.G d.t d.s ↔ x ∈ high T i (U j) := by
  rw [OddLayers.U,block d (fun l => d.G.χ l d.t = 0) _ m ((d.parity j).trans e),high]
  by_cases z : j = 0
  · subst j
    rw [if_pos (map_zero U),d.layers.zero,Submodule.mem_span_singleton,Submodule.mem_bot]
    constructor
    · rintro ⟨c,h⟩
      rw [smul_zero] at h
      exact GlobalSection.zero d (d.sub _ m) (congrArg (fun y : d.W 0 => (y : Q)) h.symm)
    intro h
    refine ⟨0,?_⟩
    rw [zero_smul]
    exact Subtype.ext (show (0 : Q) = d.f x by rw [h,map_zero])
  rw [if_neg (SectionImage.nz U d.inj z)]
  exact ((line_map d z e).test m).symm

theorem odd (m : x ∈ T.X (U j)) (e : r (U j) = 1) :
    d.f x ∈ OddLayers.M d.G d.N d.t ↔ x ∈ K T (U j) := by
  have n : d.G.χ j d.t ≠ 0 := by rw [d.parity,e]; exact one_ne_zero
  rw [OddLayers.M,block d (fun l => d.G.χ l d.t ≠ 0) _ m n]
  exact ((GlobalThin.odd d e).test m).symm

theorem eig (m : x ∈ T.X (U j)) : d.f x ∈ SpecialSizes.eig d.t (r (U j)) := by
  rw [SpecialSizes.mem,← d.parity]
  exact d.G.act _ d.layers.data.torus.1 _ _ (GlobalSection.mem d m)

end LieCharTwo.GlobalMember
