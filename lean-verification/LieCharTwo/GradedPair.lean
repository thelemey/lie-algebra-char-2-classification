import LieCharTwo.OddMatrices

namespace LieCharTwo.GradedPair

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

variable (q : Atlas G p X) (j : J G t) (ha : G.χ a t = 1)

local notation "E" => range (N i)
variable (u v : range (N i))

noncomputable def H (u v : range (N i)) (a : I) : L := ⁅OddShifts.V G p q a u, OddAtlas.Z G p q a v⁆

include ha in
theorem tor : H G p q u v a ∈ W 0 := PencilSwitch.same G (vwt G p q ha u) (wt G p q ha v)

include ha in
theorem van : G.χ a (H G p q u v a) = 0 := PencilSwitch.diag G (vwt G p q ha u) (wt G p q ha v)

theorem axis (hx : x ∈ W j.val) : ∃ c : k, ⁅high G p q j,x⁆ = c • t := by
  obtain ⟨w,z,m,e⟩ := p.mark j.val j.property.1 j.property.2
  rw [high,e,smul_lie,show ⁅(N j.val w : L),x⁆ = _ from OddLine.evaluate G p.data m ⟨x,hx⟩,smul_smul]
  exact ⟨_,rfl⟩

include ha in
theorem compare : ∃ c : k, H G p q u v a + H G p q v u (j.val+a) = c • t := by
  have b := odd G p.data j.property.2 ha rfl
  have l := G.close _ _ _ (vwt G p q ha u) _ (vwt G p q b v)
  rw [add_left_comm,PencilSwitch.cancel,add_zero] at l
  obtain ⟨c,e⟩ := axis G p q j l
  rw [leibniz_lie,up G p q j ha,up G p q j b,← add_assoc,PencilSwitch.cancel,zero_add,
    ← lie_skew (Z G p q (j.val+a) u),← neg_one_smul k,PencilTable.minus,one_smul,add_comm] at e
  exact ⟨c,e⟩

include ha in
theorem flip (hb : G.χ b t = 1) (n : b ≠ a) (l : J G t) :
    G.χ l.val (H G p q u v a) = G.χ l.val (H G p q v u b) := by
  have f : b+a ≠ 0 := fun e => n (add_right_cancel (e.trans (PencilSwitch.cancel a).symm))
  let j : J G t := ⟨b+a,f,by rw [G.add _ p.data.torus.1,hb,ha,PencilElimination.twice (k := k)]⟩
  obtain ⟨c,e⟩ := compare G p q j ha u v
  have g := congrArg (G.χ l.val) e
  rw [show j.val+a = b by change b+a+a = b; rw [add_assoc,PencilSwitch.cancel,add_zero],map_add,
    map_smul,l.property.2,smul_zero,← eq_neg_iff_add_eq_zero,PencilTable.minus] at g
  exact g

include ha in
theorem symmetric (l : J G t) : G.χ l.val (H G p q u v a) = G.χ l.val (H G p q v u a) := by
  obtain ⟨j,m,n⟩ := OddTransport.pair G p
  have b := odd G p.data j.property.2 ha rfl
  have c := odd G p.data m.property.2 ha rfl
  have jb : j.val+a ≠ a := fun e => j.property.1 (add_right_cancel (e.trans (zero_add _).symm))
  have mc : m.val+a ≠ a := fun e => m.property.1 (add_right_cancel (e.trans (zero_add _).symm))
  exact (flip G p q ha u v b jb l).trans ((flip G p q b v u c (fun e => n (add_right_cancel e.symm)) l).trans
    (flip G p q c u v ha mc.symm l))

include ha in
theorem uniform (hb : G.χ b t = 1) (l : J G t) :
    G.χ l.val (H G p q u v a) = G.χ l.val (H G p q u v b) := by
  by_cases n : b = a
  · rw [n]
  exact (flip G p q ha u v hb n l).trans (symmetric G p q hb v u l)

end LieCharTwo.GradedPair
