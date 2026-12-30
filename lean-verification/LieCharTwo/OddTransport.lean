import LieCharTwo.OddMoves

namespace LieCharTwo.OddTransport

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

open scoped Classical

omit [FiniteDimensional k L] in
include p in
theorem pair : ∃ v w : J G t, v.val ≠ w.val := by
  let E := {a // G.χ a t = 0}
  let z : E := ⟨0,SpecialSizes.zero G p.data.torus⟩
  have c := (count G p.data.torus).1
  have h : 1 < (Finset.univ.erase z).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,c]; decide
  obtain ⟨v,hv,w,hw,n⟩ := Finset.one_lt_card.mp h
  exact ⟨⟨v.val,fun a => (Finset.mem_erase.mp hv).1 (Subtype.ext a),v.property⟩,
    ⟨w.val,fun a => (Finset.mem_erase.mp hw).1 (Subtype.ext a),w.property⟩,fun a => n (Subtype.ext a)⟩

variable (v w : J G t) (n : v.val ≠ w.val)

omit [FiniteDimensional k L] in
include p n in
theorem cover (ha : G.χ a t = 0) : a = 0 ∨ a = v.val ∨ a = w.val ∨ a = v.val+w.val := by
  let E := {j // G.χ j t = 0}
  let z : E := ⟨0,SpecialSizes.zero G p.data.torus⟩
  let x : E := ⟨v.val,v.property.2⟩
  let y : E := ⟨w.val,w.property.2⟩
  let b : E := ⟨v.val+w.val,by rw [G.add _ p.data.torus.1,v.property.2,w.property.2,zero_add]⟩
  have l := line (show Pair v.val w.val from ⟨v.property.1,w.property.1,n⟩) rfl
  have hx : v.val+w.val ≠ v.val := fun e => w.property.1 (add_left_cancel (e.trans (add_zero _).symm))
  have hy : v.val+w.val ≠ w.val := fun e => v.property.1 (add_right_cancel (e.trans (zero_add _).symm))
  have eq : ({z,x,y,b} : Finset E) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,(count G p.data.torus).1]
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    all_goals
      have ne {i j : E} (h : i.val ≠ j.val) : i ≠ j := fun e => h (congrArg Subtype.val e)
    · simp only [Finset.mem_singleton]; exact ne hy.symm
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨ne n,ne hx.symm⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨ne v.property.1.symm,ne w.property.1.symm,ne l.1.2.1.symm⟩
  have h : (⟨a,ha⟩ : E) ∈ ({z,x,y,b} : Finset E) := eq.symm ▸ Finset.mem_univ _
  simpa [z,x,y,b,Subtype.ext_iff] using h

variable {V : Type*} [AddCommGroup V] [Module k V] (A B : End k V)
  (aa : A*A = 1) (bb : B*B = 1) (ab : A*B = B*A)

def move (j l : I) (A B : End k V) (a : I) :=
  if a = 0 then 1 else if a = j then A else if a = l then B else A*B

omit [CharP k 2] [FiniteDimensional k L] in
include aa bb ab in
theorem invol (j l a : I) : move j l A B a * move j l A B a = 1 := by
  unfold move
  split_ifs
  · exact one_mul _
  · exact aa
  · exact bb
  rw [← mul_assoc,mul_assoc A B A,← ab,← mul_assoc,aa,one_mul,bb]

omit [FiniteDimensional k L] in
include p n aa bb ab in
theorem shift (ha : G.χ a t = 0) :
    A * move v.val w.val A B a = move v.val w.val A B (v.val+a) ∧
    B * move v.val w.val A B a = move v.val w.val A B (w.val+a) := by
  let T := move v.val w.val A B
  have z : T 0 = 1 := by simp [T,move]
  have x : T v.val = A := by simp [T,move,v.property.1]
  have y : T w.val = B := by simp [T,move,w.property.1,n.symm]
  have l := line (show Pair v.val w.val from ⟨v.property.1,w.property.1,n⟩) rfl
  have d : T (v.val+w.val) = A*B := by simp [T,move,l.1.2.1,v.property.1,w.property.1]
  change A * T a = T (v.val+a) ∧ B * T a = T (w.val+a)
  rcases cover G p v w n ha with rfl|rfl|rfl|rfl
  · rw [z,mul_one,mul_one,add_zero,add_zero,x,y]; exact ⟨rfl,rfl⟩
  · rw [x,PencilSwitch.cancel,z,add_comm w.val,d,aa,ab]; exact ⟨rfl,rfl⟩
  · rw [y,PencilSwitch.cancel,z,d,bb]; exact ⟨rfl,rfl⟩
  rw [d,← add_assoc v.val,PencilSwitch.cancel,zero_add,add_left_comm w.val,PencilSwitch.cancel,
    add_zero,x,y,← mul_assoc,aa,one_mul,← mul_assoc,← ab,mul_assoc,bb,mul_one]
  exact ⟨rfl,rfl⟩

end LieCharTwo.OddTransport
