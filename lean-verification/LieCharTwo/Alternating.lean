import LieCharTwo.Pairing

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- The restricted square of a homogeneous vector is in the zero space. -/
theorem square_H (rank : HasRank k L 2) (full : T.Full 8) {x : L} (hx : x ∈ T.X a) :
    ∃ t : T.H, ∀ v : L, ⁅t.val,v⁆ = ⁅x,⁅x,v⁆⁆ := by
  have m : square (ad k L x) ∈ (envelope k L).toSubmodule := square_mem (ad_mem x)
  rw [(T.restricted_iff_big rank full).mpr (by decide)] at m
  obtain ⟨t,ht⟩ := m
  have h : t ∈ T.H := by
    intro i
    simp only [Pi.zero_apply,map_zero,zero_smul]
    apply simple_ad_injective (k := k)
    rw [← bracket_ad,ht,map_zero,← lie_skew,square_ad_centralizes hx i,neg_zero]
  refine ⟨⟨t,h⟩,fun v => ?_⟩
  change ⁅t,v⁆ = _
  rw [← ad_apply (k := k) t,ht,square_apply,ad_apply,ad_apply]

theorem action_alt (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0)
    {t x : L} (ht : t ∈ T.H) (hx : x ∈ T.X a) : C.B ⁅t,x⁆ x = 0 := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  obtain ⟨u,hu⟩ := square_H rank full hx
  have h : ⁅t,x⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) ht hx
  rw [← C.eval hb ha ab.symm _ h _ hx,swap_lie k ⁅t,x⁆,swap_lie k t x,← hu,C.derived hb _ u.2 _ ht]

theorem K_diag (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (x y : T.X a) :
    C.P (C.K ha x y) (C.K ha x y) = 0 := by
  obtain ⟨u,hu⟩ := square_H rank full x.2
  rw [C.P_K rank full ha]
  change C.B ⁅⁅x.val,y.val⁆ - C.B x y • (C.axis ha).val,x.val⁆ y = 0
  rw [sub_lie,smul_lie,C.axis_act ha x.2,ite_eq_left (Or.inr rfl),smul_zero,sub_zero,
    swap_lie k ⁅x.val,y.val⁆,← hu,C.action_alt rank full ha u.2 y.2]

theorem P_alt (rank : HasRank k L 2) (full : T.Full 8) : C.P.IsAlt := by
  intro z
  have ha : (![1,0] : Index 2) ≠ 0 := by decide
  have hz : z ∈ Submodule.span k {u : C.N | ∃ x y, C.K ha x y = u} := by
    rw [C.K_span rank full ha]; trivial
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,y,rfl⟩ := hu
    exact C.K_diag rank full ha x y
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add C.P,LinearMap.add_apply,map_add,map_add,hu,hv,zero_add,add_zero,
      (C.P_symm rank full).eq u v,← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]
  | smul r u _ hu => rw [map_smul C.P,LinearMap.smul_apply,map_smul,hu,smul_zero,smul_zero]

theorem N_even (rank : HasRank k L 2) (full : T.Full 8) : Even (finrank k C.N) := by
  have h : StrictFamily (fun _ : Unit => (0 : End k C.N)) := by
    refine ⟨fun n => if n = 0 then ⊥ else ⊤,by simp,⟨1,by simp⟩,?_⟩
    intros; exact Submodule.zero_mem _
  exact h.even (C.P_alt rank full) (C.P_nd rank full) (by intros; simp)

omit [IsAlgClosed k] in
theorem pair_inv (ha : a ≠ 0) {h z t : L} (hh : h ∈ T.H) (hz : z ∈ T.H) (ht : t ∈ T.J a) :
    C.pair ha ⁅h,z⁆ t = C.pair ha z ⁅h,t⁆ := by
  have m {u x : L} (hu : u ∈ T.H) (hx : x ∈ T.X a) : ⁅u,x⁆ ∈ T.X a := by
    simpa using T.bracket_mem (a := 0) hu hx
  induction ht using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hu
    rw [C.pair_apply ha (T.same_mem_H (a := 0) hh hz) hx hy,leibniz_lie h x y,map_add,
      C.pair_apply ha hz (m hh hx) hy,C.pair_apply ha hz hx (m hh hy),twice_lie k h z x,
      map_add,LinearMap.add_apply,C.invH ha h hh _ (m hz hx) y hy,add_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,lie_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,lie_smul,map_smul,hx]

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem comm_mem_N (x y : T.H) : (⟨⁅x.val,y.val⁆,T.same_mem_H (a := 0) x.2 y.2⟩ : T.H) ∈ C.N :=
  (C.mem_N _).mpr fun _ ha => C.derived ha _ x.2 _ y.2

def commN (x y : T.H) : C.N := ⟨_,C.comm_mem_N x y⟩

/-- Invariance for the action of the entire zero space. -/
theorem P_inv (rank : HasRank k L 2) (full : T.Full 8) (h : T.H) (z t : C.N) :
    C.P (C.commN h z.val) t = C.P z (C.commN h t.val) := by
  have ha : (![1,0] : Index 2) ≠ 0 := by decide
  rw [C.P_eq rank full ha,C.P_eq rank full ha]
  exact C.pair_inv ha h.2 z.val.2 (C.N_mem_J rank full ha t.2)

end LieCharTwo.Frame.Characters
