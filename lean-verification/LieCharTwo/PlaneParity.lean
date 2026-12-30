import LieCharTwo.InvariantEight
import LieCharTwo.SpecialSizes

namespace LieCharTwo.PlaneParity

open Module FanoDirections PencilTwist FullEight DualAxes SpecialSizes

def InPlane (i j a : I) := a = 0 ∨ a = i ∨ a = j ∨ a = i+j

instance (i j : I) : DecidablePred (InPlane i j) := by
  intro a; unfold InPlane; infer_instance

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 2048 in
theorem parity : ∀ i j : I, Pair i j → ∀ a b, InPlane i j (a+b) ↔ (InPlane i j a ↔ InPlane i j b) := by
  unfold InPlane Pair
  decide +kernel

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {a b : I} {x y : L}

abbrev inside := InPlane z.i z.j

theorem origin : inside z 0 := Or.inl rfl

theorem outside : ∃ a, ¬ inside z a := by
  obtain ⟨a,_,_,n,_,j,i,e⟩ := PencilPropagation.basis _ _ z.pair
  exact ⟨a,by rintro (r|r|r|r); exact n r; exact i r.symm; exact j r.symm; exact e r.symm⟩

theorem count : Fintype.card {a // inside z a} = 4 ∧ Fintype.card {a // ¬ inside z a} = 4 := by
  obtain ⟨l,n⟩ := outside z
  have t (a : I) : inside z (l+a) ↔ ¬ inside z a := by
    change InPlane z.i z.j (l+a) ↔ ¬ InPlane z.i z.j a
    rw [parity _ _ z.pair]; exact ⟨fun h t => n (h.mpr t),fun h => iff_of_false n h⟩
  let e : {a // inside z a} ≃ {a // ¬ inside z a} :=
    { toFun := fun a => ⟨l+a.val,fun u => (t _).mp u a.property⟩
      invFun := fun a => ⟨l+a.val,(t _).mpr a.property⟩
      left_inv := fun a => Subtype.ext (by change l+(l+a.val) = a.val; rw [← add_assoc,PencilSwitch.cancel,zero_add])
      right_inv := fun a => Subtype.ext (by change l+(l+a.val) = a.val; rw [← add_assoc,PencilSwitch.cancel,zero_add]) }
  have h := Fintype.card_congr e
  have m := Fintype.card_subtype_compl (inside z)
  have f : Fintype.card I = 8 := by decide
  rw [f,← h] at m
  rw [← h]
  omega

noncomputable def plus := piece T.X (inside z)
noncomputable def minus := piece T.X (fun a => ¬ inside z a)

theorem part {A : I → Prop} (n : A a) : T.X a ≤ piece T.X A :=
  le_iSup (fun b : {b // A b} => T.X b.val) ⟨a,n⟩

theorem combine {A B C : I → Prop} (rule : ∀ a b, A a → B b → C (a+b))
    (hx : x ∈ piece T.X A) (hy : y ∈ piece T.X B) : ⁅x,y⁆ ∈ piece T.X C := by
  refine Submodule.iSup_induction (fun a : {a // A a} => T.X a.val)
    (motive := fun v => ⁅v,y⁆ ∈ piece T.X C) hx ?_ (by simp) ?_
  · intro a v hv
    refine Submodule.iSup_induction (fun b : {b // B b} => T.X b.val)
      (motive := fun w => ⁅v,w⁆ ∈ piece T.X C) hy ?_ (by simp) ?_
    · intro b w hw
      exact part (T := T) (rule _ _ a.property b.property) (T.bracket_mem hv hw)
    intro w u hw hu; rw [lie_add]; exact Submodule.add_mem _ hw hu
  intro u v hu hv; rw [add_lie]; exact Submodule.add_mem _ hu hv

theorem even (hx : x ∈ plus z) (hy : y ∈ plus z) : ⁅x,y⁆ ∈ plus z :=
  combine (T := T) (A := inside z) (B := inside z) (C := inside z)
    (fun a b ha hb => (parity _ _ z.pair a b).mpr (iff_of_true ha hb)) hx hy

theorem mixed (hx : x ∈ plus z) (hy : y ∈ minus z) : ⁅x,y⁆ ∈ minus z :=
  combine (T := T) (A := inside z) (B := fun i => ¬inside z i) (C := fun i => ¬inside z i)
    (fun a b ha hb h => hb (((parity _ _ z.pair a b).mp h).mp ha)) hx hy

theorem odd (hx : x ∈ minus z) (hy : y ∈ minus z) : ⁅x,y⁆ ∈ plus z :=
  combine (T := T) (A := fun i => ¬inside z i) (B := fun i => ¬inside z i) (C := inside z)
    (fun a b ha hb => (parity _ _ z.pair a b).mpr (iff_of_false ha hb)) hx hy

noncomputable def alg : LieSubalgebra k L := {
  toSubmodule := plus z
  lie_mem' := fun hx hy => even z hx hy }

variable [FiniteDimensional k L]

theorem dimensions : finrank k (plus z) = 26 ∧ finrank k (minus z) = 32 := by
  obtain ⟨a,b⟩ := count z
  rw [plus,minus,size T.directSum,size T.directSum]
  constructor
  · let r : {j // inside z j} := ⟨0,origin z⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have e : finrank k (T.X r.val) = 2 := z.dim
    have f (j : {j // inside z j}) (hj : j ∈ Finset.univ.erase r) :
        finrank k (T.X j.val) = 8 :=
      p.full.2 j.val (fun q => (Finset.mem_erase.mp hj).1 (Subtype.ext q))
    rw [e,Finset.sum_congr rfl f,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ,a]
    decide
  have f (j : {j // ¬inside z j}) (_ : j ∈ Finset.univ) : finrank k (T.X j.val) = 8 :=
    p.full.2 j.val (fun q => j.property (Or.inl q))
  rw [Finset.sum_congr rfl f,Finset.sum_const,Finset.card_univ,b]
  decide

theorem complement : IsCompl (plus z) (minus z) := by
  have top : plus z ⊔ minus z = ⊤ := by
    apply top_unique
    rw [← T.span_weights]
    apply iSup_le
    intro a; by_cases e : inside z a
    · exact le_sup_of_le_left (part (T := T) e)
    exact le_sup_of_le_right (part (T := T) (A := fun i => ¬ inside z i) e)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (plus z) (minus z)
  rw [top,finrank_top,(dimensions z).1,(dimensions z).2,T.dim_full p.full,z.dim] at h
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)),codisjoint_iff.mpr top⟩

end LieCharTwo.PlaneParity
