import LieCharTwo.SquareEight

namespace LieCharTwo
open Module LinearMap
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W]

abbrev Pairs (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- Alternating actions vanishing on U are detected on pairs in any complement. -/
theorem bound_by_codim (D : W →ₗ[k] End k V) (faith : ∀ t, (∀ x, D t x = 0) → t = 0)
    {B : LinearMap.BilinForm k V} (nd : B.Nondegenerate)
    (sym : ∀ t x y, B (D t x) y = B (D t y) x) (alt : ∀ t x, B (D t x) x = 0)
    (U : Submodule k V) (kill : ∀ t, ∀ x ∈ U, D t x = 0) :
    finrank k W ≤ Fintype.card (Pairs (finrank k V - finrank k U)) := by
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl U
  let d := finrank k V - finrank k U
  have hd : finrank k Y = d := by
    have := Submodule.finrank_add_eq_of_isCompl hY
    unfold d; omega
  let v := Module.finBasisOfFinrankEq k Y hd
  have extend (t : W) (x : V) (hx : ∀ i, B (D t x) (v i) = 0) : D t x = 0 := by
    apply nd.1
    intro y
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp (by rw [hY.sup_eq_top]; trivial : y ∈ U ⊔ Y)
    rw [map_add,sym t x u,kill t u hu,map_zero,LinearMap.zero_apply,zero_add]
    have le : Submodule.span k (Set.range v) ≤ LinearMap.ker ((B (D t x)).domRestrict Y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩; exact hx i
    rw [v.span_eq] at le
    exact le (Submodule.mem_top : (⟨w,hw⟩ : Y) ∈ _)
  let F : W →ₗ[k] Pairs d → k := LinearMap.pi fun p =>
    (B.flip (v p.val.2)).comp ((LinearMap.applyₗ (v p.val.1).val).comp D)
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    have upper (i j : Fin d) (ij : i < j) : B (D t (v i)) (v j) = 0 := congrFun ht ⟨(i,j),ij⟩
    apply faith t
    intro x
    apply extend t x
    intro i
    have e : D t (v i) = 0 := by
      apply extend
      intro j
      rcases lt_trichotomy i j with l | rfl | g
      · exact upper i j l
      · exact alt t _
      · exact (sym t _ _).trans (upper j i g)
    rw [sym,e,map_zero,LinearMap.zero_apply]
  simpa only [finrank_pi] using finrank_le_finrank_of_injective inj

end LieCharTwo

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- Common nullspace and the radical of the restricted form on it. -/
def U (a : Index 2) : Submodule k (T.X a) := ⨅ z : C.N, LinearMap.ker (C.actionN a z)

def U₀ (a : Index 2) := C.U a ⊓ (C.B.restrict (T.X a)).orthogonal (C.U a)

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] in
theorem mem_U (x : T.X a) : x ∈ C.U a ↔ ∀ z, C.actionN a z x = 0 := Submodule.mem_iInf _

theorem action_faith (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0)
    (z : C.N) (kill : ∀ x, C.actionN a z x = 0) : z = 0 := by
  apply Subtype.ext
  apply C.faithful rank full ha z.2
  intro x hx
  exact (C.actionN_val z ⟨x,hx⟩).symm.trans (congrArg Subtype.val (kill ⟨x,hx⟩))

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem action_sym (ha : a ≠ 0) (z : C.N) (x y : T.X a) :
    C.B (C.actionN a z x) y = C.B (C.actionN a z y) x := by
  rw [C.actionN_val,C.actionN_val,C.invH ha _ z.val.2 _ x.2 _ y.2,C.sym]

theorem U_upper (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0) :
    finrank k (C.U a) ≤ 4 := by
  have low := C.N_ge_four rank full hn
  have le := bound_by_codim (C.actionN a) (C.action_faith rank full ha) (C.forms.nd a ha)
    (C.action_sym ha) (fun z x => by
      change C.B (C.actionN a z x) x = 0
      rw [C.actionN_val,C.action_alt rank full ha z.val.2 x.2])
    (C.U a) (fun z x hx => (C.mem_U x).mp hx z)
  have dim : finrank k (T.X a) = 8 := full.2 a ha
  by_contra! h
  have small : ∀ d : ℕ, d ≤ 3 → Fintype.card (Pairs d) ≤ 3 := by
    intro d hd; interval_cases d <;> decide
  exact (by omega : ¬ finrank k C.N ≤ 3) (le.trans (small _ (by omega)))

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem action_orth (ha : a ≠ 0) (z : C.N) (x : T.X a) :
    C.actionN a z x ∈ (C.B.restrict (T.X a)).orthogonal (C.U a) := by
  intro y hy
  change C.B y (C.actionN a z x) = 0
  rw [C.sym,C.action_sym ha,(C.mem_U y).mp hy z]
  simp

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem action_strict (ha : a ≠ 0) : StrictFamily (C.actionN a) := by
  obtain ⟨S,hS,top,step⟩ := C.strict a ha
  refine ⟨S,hS,top,?_⟩
  intro n z x hx
  rw [C.actionN_adjust ha]
  exact step n z.val x hx

/-- The second step of the common filtration maps into the radical of U. -/
theorem second_vector (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0) :
    ∃ v : T.X a, v ∉ C.U a ∧ ∀ z, C.actionN a z v ∈ C.U₀ a := by
  have ne : ¬ (⊤ : Submodule k (T.X a)) ≤ C.U a := by
    intro h
    have g := Submodule.finrank_mono h
    rw [finrank_top,show finrank k (T.X a) = 8 from full.2 a ha] at g
    have := C.U_upper rank full hn ha
    omega
  obtain ⟨v,_,nv,hv⟩ := (C.action_strict ha).step (fun _ _ _ => trivial) ne
  exact ⟨v,nv,fun z => ⟨hv z,C.action_orth ha z v⟩⟩

noncomputable def Kmap (ha : a ≠ 0) (v : T.X a) : T.X a →ₗ[k] C.N where
  toFun := C.K ha v
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change ⁅v.val,x.val+y.val⁆ - C.B v (x.val+y.val) • (C.axis ha).val =
      (⁅v.val,x.val⁆ - C.B v x • (C.axis ha).val) + (⁅v.val,y.val⁆ - C.B v y • (C.axis ha).val)
    rw [lie_add,map_add,add_smul]; abel
  map_smul' r x := by
    apply Subtype.ext
    apply Subtype.ext
    change ⁅v.val,r • x.val⁆ - C.B v (r • x.val) • (C.axis ha).val =
      r • (⁅v.val,x.val⁆ - C.B v x • (C.axis ha).val)
    rw [lie_smul,map_smul,smul_eq_mul,mul_smul,smul_sub]

def orbit (v : T.X a) : Submodule k (T.X a) := LinearMap.range ((C.actionN a).flip v)

theorem ker_Kmap (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (v : T.X a) :
    LinearMap.ker (C.Kmap ha v) = (C.B.restrict (T.X a)).orthogonal (C.orbit v) := by
  ext x
  change C.K ha v x = 0 ↔ ∀ y ∈ C.orbit v, C.B y.val x = 0
  constructor
  · rintro h _ ⟨z,rfl⟩
    change C.B (C.actionN a z v) x = 0
    rw [C.actionN_val,← C.P_K rank full ha z v x,h,map_zero]
  · intro h
    apply (C.P_nd rank full).2
    intro z
    rw [C.P_K rank full ha,← C.actionN_val z v]
    exact h _ ⟨z,rfl⟩

theorem rank_Kmap (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (v : T.X a) :
    finrank k (LinearMap.range (C.Kmap ha v)) = finrank k (C.orbit v) := by
  have d := (C.Kmap ha v).finrank_range_add_finrank_ker
  rw [C.ker_Kmap rank full ha] at d
  have e := LinearMap.BilinForm.finrank_add_finrank_orthogonal (C.forms.alt _ ha).isRefl (C.orbit v)
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot (C.forms.nd _ ha),inf_bot_eq,finrank_bot] at e
  rw [add_zero] at e
  exact Nat.add_right_cancel (d.trans e.symm)

omit [LieAlgebra.IsSimple k L] [IsAlgClosed k] [FiniteDimensional k L] in
theorem orbit_le (v : T.X a) (S : Submodule k (T.X a)) : C.orbit v ≤ S ↔ ∀ z, C.actionN a z v ∈ S := by
  constructor
  · exact fun h z => h (show C.actionN a z v ∈ C.orbit v from ⟨z,rfl⟩)
  · rintro h _ ⟨z,rfl⟩; exact h z

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem action_comm (z t : C.N) (x : T.X a) :
    C.actionN a (C.commN z.val t.val) x = C.actionN a z (C.actionN a t x) + C.actionN a t (C.actionN a z x) := by
  apply Subtype.ext
  simp only [Submodule.coe_add,C.actionN_val]
  exact twice_lie k _ _ _

theorem K_central (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {v : T.X a}
    (hv : C.orbit v ≤ C.U a) (x : T.X a) (z : C.N) : C.commN z.val (C.K ha v x).val = 0 := by
  apply (C.P_nd rank full).2
  intro t
  have h := (C.orbit_le v _).mp hv
  rw [← C.P_inv rank full z.val t (C.K ha v x),C.P_K rank full ha,← C.actionN_val _ v,
    C.action_comm,(C.mem_U _).mp (h t) z,(C.mem_U _).mp (h z) t,add_zero]
  simp

theorem K_diagonal_mem (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (v x : T.X a) :
    C.actionN a (C.K ha v x) x ∈ C.orbit v := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  exact ⟨C.eta rank full ha hb ab x,C.eta_act rank full ha hb ab x v⟩

end LieCharTwo.Frame.Characters
