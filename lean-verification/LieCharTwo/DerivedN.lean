import LieCharTwo.SmallOrbit

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- The orthogonal complement of the common kernel. -/
def perp (a : Index 2) := (C.B.restrict (T.X a)).orthogonal (C.U a)

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem action_perp (ha : a ≠ 0) (z : C.N) (x : T.X a) : C.actionN a z x ∈ C.perp a :=
  C.action_orth ha z x

omit [IsAlgClosed k] in
theorem perp_perp (ha : a ≠ 0) : (C.B.restrict (T.X a)).orthogonal (C.perp a) = C.U a :=
  LinearMap.BilinForm.orthogonal_orthogonal (C.forms.nd a ha) (C.forms.alt _ ha).isRefl _

omit [IsAlgClosed k] in
theorem perp_dim (full : T.Full 8) (ha : a ≠ 0) (three : finrank k (C.U a) = 3) :
    finrank k (C.perp a) = 5 := by
  have d := LinearMap.BilinForm.finrank_add_finrank_orthogonal (C.forms.alt _ ha).isRefl (C.U a)
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot (C.forms.nd _ ha),inf_bot_eq,finrank_bot,add_zero,
    show finrank k (T.X a) = 8 from full.2 a ha,three] at d
  change 3 + finrank k (C.perp a) = 8 at d
  omega

theorem orbit_ge_two (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {v : T.X a}
    (nv : v ∉ C.U a) : 2 ≤ finrank k (C.orbit v) := by
  by_contra! h
  have close (x y : T.X a) : C.actionN a (C.K ha v x) y ∈ C.orbit v := by
    by_contra out
    have g := C.K_two_steps rank full ha out le_rfl le_top (Submodule.mem_top) (Submodule.mem_top)
    rw [finrank_top] at g
    have r := (C.Kmap ha v).finrank_range_add_finrank_ker
    rw [C.rank_Kmap rank full ha] at r
    omega
  have zero : ∀ d : ℕ, d < 2 → Fintype.card (Pairs d) = 0 := by
    intro d hd; interval_cases d <;> decide
  have z := C.orbit_bound rank full ha v _ close
  rw [zero _ h] at z
  have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero z)
  exact nv ((C.mem_U v).mpr fun n => (C.orbit_le v ⊥).mp bot.le n)

/-- The induced action on the symplectic plane Uᗮ/U vanishes. -/
theorem perp_to_U (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) (z : C.N) {x : T.X a} (hx : x ∈ C.perp a) :
    C.actionN a z x ∈ C.U a := by
  have iso : C.U a ≤ C.perp a := C.U_isotropic rank full hn ha
  have five := C.perp_dim full ha three
  have ne : ¬ C.perp a ≤ C.U a := fun le => by have := Submodule.finrank_mono le; omega
  obtain ⟨v,hv,nv,h⟩ := (C.action_strict ha).step (fun t w _ => C.action_perp ha t w) ne
  by_contra out
  let S := C.perp a ⊓ (C.U a).comap (C.actionN a z)
  let Q := C.perp a ⊓ LinearMap.ker ((C.B.restrict (T.X a)) (C.actionN a z x))
  have i : C.U a < S := by
    refine lt_of_le_not_ge (le_inf iso ?_) fun le => nv (le ⟨hv,h z⟩)
    intro u hu
    change C.actionN a z u ∈ C.U a
    rw [(C.mem_U u).mp hu]; exact Submodule.zero_mem _
  have j : S < Q := by
    refine lt_of_le_not_ge (le_inf inf_le_left ?_) ?_
    · intro u hu
      change C.B (C.actionN a z x) u = 0
      rw [C.action_sym ha]
      exact hx _ hu.2
    intro le
    have e : C.B (C.actionN a z x) x = 0 := by
      rw [C.actionN_val,C.action_alt rank full ha z.val.2 x.2]
    exact out (le (show x ∈ Q from ⟨hx,e⟩)).2
  have l : Q < C.perp a := by
    refine lt_of_le_not_ge inf_le_left fun le => out ?_
    rw [← C.perp_perp ha]
    intro y hy
    change C.B y (C.actionN a z x) = 0
    rw [C.sym]; exact (le hy).2
  have hi := Submodule.finrank_lt_finrank_of_lt i
  have hj := Submodule.finrank_lt_finrank_of_lt j
  have hl := Submodule.finrank_lt_finrank_of_lt l
  omega

def centralN : Submodule k C.N where
  carrier := {z | ∀ n : C.N, ⁅z.val.val,n.val.val⁆ = 0}
  zero_mem' := fun _ => zero_lie _
  add_mem' := by
    intro x y hx hy n
    change ⁅x.val.val + y.val.val,n.val.val⁆ = 0
    rw [add_lie,hx n,hy n,add_zero]
  smul_mem' := by
    intro r x hx n
    change ⁅r • x.val.val,n.val.val⁆ = 0
    rw [smul_lie,hx n,smul_zero]

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem central_iff (z : C.N) : z ∈ C.centralN ↔ ∀ n : C.N, C.commN z.val n.val = 0 := by
  constructor
  · intro h n; exact Subtype.ext (Subtype.ext (h n))
  · intro h n; exact congrArg (fun u : C.N => u.val.val) (h n)

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem central_commute {z : C.N} (hz : z ∈ C.centralN) (n : C.N) (x : T.X a) :
    C.actionN a z (C.actionN a n x) = C.actionN a n (C.actionN a z x) := by
  have h := C.action_comm z n x
  rw [(C.central_iff z).mp hz n,map_zero,LinearMap.zero_apply] at h
  exact (eq_neg_of_add_eq_zero_left h.symm).trans
    (neg_eq_of_add_eq_zero_left (by rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]))

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem comm_swap (z n : C.N) : C.commN z.val n.val = C.commN n.val z.val :=
  Subtype.ext (Subtype.ext (swap_lie k z.val.val n.val.val))

theorem comm_pair (rank : HasRank k L 2) (full : T.Full 8) (x y z : C.N) :
    C.P (C.commN x.val y.val) z = C.P (C.commN y.val z.val) x := by
  rw [C.comm_swap x y,C.P_inv rank full y.val x z,(C.P_symm rank full).eq]

noncomputable def derivedN := C.P.orthogonal C.centralN

theorem derived_le (rank : HasRank k L 2) (full : T.Full 8) (S : Submodule k C.N) :
    C.derivedN ≤ S ↔ ∀ x y : C.N, C.commN x.val y.val ∈ S := by
  constructor
  · intro h x y
    apply h
    intro z hz
    change C.P z (C.commN x.val y.val) = 0
    rw [← C.P_inv rank full x.val z y,C.comm_swap x z,(C.central_iff z).mp hz x,map_zero,LinearMap.zero_apply]
  · intro h t ht
    rw [← LinearMap.BilinForm.orthogonal_orthogonal (C.P_nd rank full) (C.P_alt rank full).isRefl S]
    intro z hz
    apply ht
    rw [C.central_iff]
    intro n
    apply (C.P_nd rank full).1
    intro y
    rw [C.comm_pair rank full z n y]
    exact hz _ (h n y)

theorem dim_central (rank : HasRank k L 2) (full : T.Full 8) :
    finrank k C.centralN + finrank k C.derivedN = finrank k C.N := by
  have e := LinearMap.BilinForm.finrank_add_finrank_orthogonal (C.P_alt rank full).isRefl C.centralN
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot (C.P_nd rank full),inf_bot_eq,finrank_bot,add_zero] at e
  exact e

/-- The nonzero alternating triple product P([x,y],z) forces codimension
at least three for the centre. -/
theorem derived_small (rank : HasRank k L 2) (full : T.Full 8) (small : finrank k C.derivedN ≤ 2) :
    C.centralN = ⊤ := by
  apply top_unique
  intro x _
  rw [C.central_iff]
  intro y
  by_contra ne
  let S := C.centralN ⊔ Submodule.span k {x}
  let Q := LinearMap.ker (C.P (C.commN x.val y.val))
  have i : C.centralN < S := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    exact ne ((C.central_iff _).mp (h (Submodule.mem_sup_right (Submodule.subset_span (by simp)))) y)
  have alt (x y : C.N) : C.P (C.commN x.val y.val) y = 0 := by
    rw [C.comm_pair rank full x y y,show C.commN y.val y.val = 0 from
      Subtype.ext (Subtype.ext (lie_self y.val.val)),map_zero,LinearMap.zero_apply]
  have j : S < Q := by
    refine lt_of_le_not_ge (sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))) ?_
    · intro z hz
      change C.P (C.commN x.val y.val) z = 0
      rw [C.comm_pair rank full x y z,C.comm_swap y z,(C.central_iff z).mp hz y,map_zero,LinearMap.zero_apply]
    · change C.P (C.commN x.val y.val) x = 0
      rw [C.comm_swap x y,alt]
    intro le
    obtain ⟨z,hz,w,hw,e⟩ := Submodule.mem_sup.mp (le (show y ∈ Q from alt x y))
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    apply ne
    rw [← e]
    apply Subtype.ext
    apply Subtype.ext
    change ⁅x.val.val,z.val.val + r • x.val.val⁆ = 0
    rw [lie_add,lie_smul,lie_self,smul_zero,add_zero,swap_lie k]
    exact hz x
  have l : Q < ⊤ := by
    apply lt_of_le_not_ge le_top
    exact fun h => ne ((C.P_nd rank full).1 _ fun z => h (Submodule.mem_top : z ∈ _))
  have hi := Submodule.finrank_lt_finrank_of_lt i
  have hj := Submodule.finrank_lt_finrank_of_lt j
  have hl := Submodule.finrank_lt_finrank_of_lt l
  rw [finrank_top] at hl
  have := C.dim_central rank full
  omega

def intoN (S : Submodule k (T.X a)) : Submodule k C.N where
  carrier := {t | ∀ x, C.actionN a t x ∈ S}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro t u ht hu x
    rw [map_add,LinearMap.add_apply]; exact S.add_mem (ht x) (hu x)
  smul_mem' := by
    intro r t ht x
    rw [map_smul,LinearMap.smul_apply]; exact S.smul_mem r (ht x)

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] [CharP k 2] in
theorem Image.bound_space {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] (D : W →ₗ[k] End k V) (faith : ∀ t, (∀ x, D t x = 0) → t = 0)
    {B : LinearMap.BilinForm k V} (nd : B.Nondegenerate) (ba : B.IsAlt)
    (sym : ∀ t x y, B (D t x) y = B (D t y) x) (alt : ∀ t x, B (D t x) x = 0)
    (S : Submodule k V) (p : Submodule k W) (into : ∀ t ∈ p, ∀ y, D t y ∈ S) :
    finrank k p ≤ Fintype.card (Pairs (finrank k S)) :=
  Image.bound (D.comp p.subtype) (fun t h => Subtype.ext (faith t.val h))
    nd ba (fun t => sym t.val) (fun t => alt t.val) S (fun t => into t.val t.2)

theorem intoN_dim (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0)
    (S : Submodule k (T.X a)) : finrank k (C.intoN S) ≤ Fintype.card (Pairs (finrank k S)) := by
  have alt (t : C.N) (x : T.X a) : C.B (C.actionN a t x) x = 0 := by
    rw [C.actionN_val,C.action_alt rank full ha t.val.2 x.2]
  exact Image.bound_space (C.actionN a) (C.action_faith rank full ha) (C.forms.nd a ha)
    (C.forms.alt _ ha) (C.action_sym ha) alt S (C.intoN S) (fun _ ht => ht)

theorem derived_into (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0)
    {S : Submodule k (T.X a)} (h : ∀ t : C.N, ∀ x ∈ C.perp a, C.actionN a t x ∈ S) :
    C.derivedN ≤ C.intoN S := by
  rw [C.derived_le rank full]
  intro t u x
  rw [C.action_comm]
  exact S.add_mem (h t _ (C.action_perp ha u x)) (h u _ (C.action_perp ha t x))

end LieCharTwo.Frame.Characters
