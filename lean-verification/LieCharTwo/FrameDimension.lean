import LieCharTwo.FrameDiagonal
import LieCharTwo.Switch

namespace LieCharTwo.FrameDimension

open Module LinearMap

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  (T : Frame k L n) (s : T.SelfCentralizing)

theorem central {D : LieDerivation k L L} (h : D ∈ Submodule.span k (Set.range T.op)) :
    D ∈ T.C := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    refine ⟨T.inside i,fun j => ?_⟩
    ext x; rw [LieDerivation.lie_apply,T.commute,sub_self]; rfl
  | zero => exact ⟨(envelope k L).zero_mem,fun _ => lie_zero _⟩
  | add u v _ _ a b =>
    exact ⟨(envelope k L).add_mem a.1 b.1,fun i => by rw [lie_add,a.2,b.2,zero_add]⟩
  | smul a u _ b => exact ⟨(envelope k L).smul_mem _ b.1,fun i => by rw [lie_smul,b.2,smul_zero]⟩

include s in
theorem total : (envelope k L).toSubmodule = Submodule.span k (Set.range T.op) ⊔ range (ad k L) := by
  let V := Submodule.span k (Set.range T.op) ⊔ range (ad k L)
  have inner (x : L) : ad k L x ∈ V := Submodule.mem_sup_right ⟨x,rfl⟩
  have sq (x : L) : square (ad k L x) ∈ V := by
    have m : x ∈ ⨆ a, T.X a := by rw [T.span_weights]; trivial
    refine Submodule.iSup_induction T.X (motive := fun v => square (ad k L v) ∈ V) m
      (fun a v h => Submodule.mem_sup_left (s _ (Frame.square_central h))) ?_ ?_
    · have e : square (ad k L 0) = 0 := by ext v; simp
      rw [e]; exact V.zero_mem
    intro u v a b; rw [Frame.sq_ad]; exact V.add_mem (V.add_mem a b) (inner _)
  apply le_antisymm
  · intro D h
    change Generated D at h
    induction h with
    | base x => exact inner x
    | add _ _ u v => exact V.add_mem u v
    | smul r _ u => exact V.smul_mem r u
    | bracket a _ _ _ => exact Submodule.mem_sup_right (envelope_bracket_inner a _)
    | sq _ u =>
      obtain ⟨A,m,B,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp u
      have c := central T m
      have t : square A ∈ T.C := by
        refine ⟨square_mem c.1,fun i => ?_⟩
        rw [← lie_skew,square_bracket,← lie_skew (T.op i) A,c.2,neg_zero,lie_zero,neg_zero]
      rw [Frame.sq_add,bracket_ad]
      exact V.add_mem (V.add_mem (Submodule.mem_sup_left (s _ t)) (sq x)) (inner _)
  exact sup_le (fun _ m => (central T m).1) (by rintro _ ⟨x,rfl⟩; exact ad_mem x)

variable [LieAlgebra.IsSimple k L]

include s in
theorem overlap : Submodule.span k (Set.range T.op) ⊓ range (ad k L) = T.H.map (ad k L) := by
  apply le_antisymm
  · rintro _ ⟨m,⟨x,rfl⟩⟩
    refine ⟨x,fun i => ?_,rfl⟩
    have g := (central T m).2 i
    rw [bracket_ad] at g
    have e := (injective_iff_map_eq_zero _).mp (simple_ad_injective (k := k)) _ g
    simp [e]
  exact le_inf (FrameDiagonal.toral T s) (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)

include s in
theorem dimension [FiniteDimensional k L] :
    finrank k (envelope k L) + finrank k T.H = n + finrank k L := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span k (Set.range T.op)) (range (ad k L))
  rw [← total T s,overlap T s,
    ← (T.H.equivMapOfInjective (ad k L) simple_ad_injective).finrank_eq,
    finrank_span_eq_card T.independent,Fintype.card_fin,finrank_range_of_inj simple_ad_injective] at t
  exact t

end LieCharTwo.FrameDimension
