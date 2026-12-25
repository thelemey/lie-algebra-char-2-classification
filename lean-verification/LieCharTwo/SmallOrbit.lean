import LieCharTwo.CommonKernel

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- Polarization of (3) in Note 24. -/
theorem K_cross (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (v x y : T.X a) :
    C.actionN a (C.K ha v x) y + C.actionN a (C.K ha v y) x ∈ C.orbit v := by
  have h := C.K_diagonal_mem rank full ha v (x+y)
  change C.actionN a (C.Kmap ha v (x+y)) (x+y) ∈ _ at h
  rw [map_add (C.Kmap ha v),map_add (C.actionN a),LinearMap.add_apply,map_add,map_add,add_assoc,← add_assoc
    (C.actionN a (C.Kmap ha v x) y)] at h
  exact ((C.orbit v).add_mem_iff_left (C.K_diagonal_mem rank full ha v y)).mp
    (((C.orbit v).add_mem_iff_right (C.K_diagonal_mem rank full ha v x)).mp h)

/-- If a mixed product escapes Nv, x and y remain independent modulo ker K(v,-).
This forces two strict inclusions inside any subspace containing x and y. -/
theorem K_two_steps (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {v x y : T.X a}
    (out : C.actionN a (C.K ha v x) y ∉ C.orbit v) {S Q : Submodule k (T.X a)}
    (le : S ≤ LinearMap.ker (C.Kmap ha v)) (sub : S ≤ Q) (hx : x ∈ Q) (hy : y ∈ Q) :
    finrank k S + 2 ≤ finrank k Q := by
  let W := S ⊔ Submodule.span k {x}
  have low : S < W := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have e : C.K ha v x = 0 := le (h (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
    exact out (by rw [e,map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _)
  have high : W < Q := by
    refine lt_of_le_not_ge (sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) ?_
    intro h
    obtain ⟨z,hz,u,hu,e⟩ := Submodule.mem_sup.mp (h hy)
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    have eq : C.K ha v y = r • C.K ha v x := by
      change C.Kmap ha v y = r • C.Kmap ha v x
      rw [← e,map_add,map_smul,show C.Kmap ha v z = 0 from le hz,zero_add]
    have m : C.actionN a (C.K ha v y) x ∈ C.orbit v := by
      rw [eq,map_smul,LinearMap.smul_apply]
      exact (C.orbit v).smul_mem _ (C.K_diagonal_mem rank full ha v x)
    exact out (((C.orbit v).add_mem_iff_left m).mp (C.K_cross rank full ha v x y))
  have := Submodule.finrank_lt_finrank_of_lt low
  have := Submodule.finrank_lt_finrank_of_lt high
  omega

theorem K_low_orbit (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {v : T.X a}
    (hv : C.orbit v ≤ C.U a) (x y : T.X a) (n : C.N) :
    C.actionN a n (C.actionN a (C.K ha v x) y) ∈ C.orbit v ∧
    C.B (C.actionN a n (C.actionN a (C.K ha v x) y)) x = 0 := by
  have e : C.K ha v (C.actionN a n y) = 0 := by
    change C.actionN a n y ∈ LinearMap.ker (C.Kmap ha v)
    rw [C.ker_Kmap rank full ha]
    exact fun t ht => C.action_orth ha n y t (hv ht)
  have m := C.K_cross rank full ha v x (C.actionN a n y)
  rw [e,map_zero,LinearMap.zero_apply,add_zero] at m
  have eq := C.action_comm n (C.K ha v x) y
  rw [C.K_central rank full ha hv x n,map_zero,LinearMap.zero_apply] at eq
  rw [eq_neg_of_add_eq_zero_left eq.symm,neg_eq_of_add_eq_zero_left (by rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul])]
  refine ⟨m,?_⟩
  rw [C.action_sym ha]
  exact C.action_orth ha n y _ (hv (C.K_diagonal_mem rank full ha v x))

/-- With orbit dimension at most two, all K(v,x) have image in U. -/
theorem K_image_U (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) {v : T.X a}
    (hv : C.orbit v ≤ C.U a) (dim : finrank k (C.orbit v) ≤ 2) (x y : T.X a) :
    C.actionN a (C.K ha v x) y ∈ C.U a := by
  rw [C.mem_U]
  intro n
  by_contra ne
  let d := C.actionN a n (C.actionN a (C.K ha v x) y)
  have out : C.actionN a (C.K ha v x) y ∉ C.orbit v := fun h => ne ((C.mem_U _).mp (hv h) n)
  obtain ⟨md,hx⟩ := C.K_low_orbit rank full ha hv x y n
  have hy : C.B d y = 0 := by
    have e := (C.mem_U _).mp (hv (C.K_cross rank full ha v x y)) n
    rw [map_add] at e
    have eq : d = C.actionN a n (C.actionN a (C.K ha v y) x) :=
      (eq_neg_of_add_eq_zero_left e).trans (neg_eq_of_add_eq_zero_left (by rw [← two_smul k,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_smul]))
    rw [eq]; exact (C.K_low_orbit rank full ha hv y x n).2
  let Q := LinearMap.ker ((C.B.restrict (T.X a)) d)
  have lt : Q < ⊤ := by
    apply lt_of_le_not_ge le_top
    exact fun h => ne ((C.forms.nd a ha).1 d fun t => h (Submodule.mem_top : t ∈ _))
  have sub : LinearMap.ker (C.Kmap ha v) ≤ Q := by
    rw [C.ker_Kmap rank full ha]
    exact fun t ht => ht d md
  have steps := C.K_two_steps rank full ha out le_rfl sub hx hy
  have h := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top] at h
  have r := (C.Kmap ha v).finrank_range_add_finrank_ker
  rw [C.rank_Kmap rank full ha] at r
  omega

namespace Image
variable {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W]

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] [CharP k 2] in
theorem bound (D : W →ₗ[k] End k V) (faith : ∀ t, (∀ x, D t x = 0) → t = 0)
    {B : LinearMap.BilinForm k V} (nd : B.Nondegenerate) (ba : B.IsAlt)
    (sym : ∀ t x y, B (D t x) y = B (D t y) x) (alt : ∀ t x, B (D t x) x = 0)
    (S : Submodule k V) (into : ∀ t x, D t x ∈ S) :
    finrank k W ≤ Fintype.card (Pairs (finrank k S)) := by
  have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal ba.isRefl S
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot nd,inf_bot_eq,finrank_bot,add_zero] at dim
  have kill (t : W) (x) (hx : x ∈ B.orthogonal S) : D t x = 0 := by
    apply nd.1
    intro y
    rw [sym]
    exact hx _ (into t y)
  have le := bound_by_codim D faith nd sym alt _ kill
  have e : finrank k V - finrank k (B.orthogonal S) = finrank k S := by omega
  rw [e] at le
  exact le

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] [CharP k 2] in
theorem bound_sub (D : W →ₗ[k] End k V) (faith : ∀ t, (∀ x, D t x = 0) → t = 0)
    {B : LinearMap.BilinForm k V} (nd : B.Nondegenerate) (ba : B.IsAlt)
    (sym : ∀ t x y, B (D t x) y = B (D t y) x) (alt : ∀ t x, B (D t x) x = 0)
    (S : Submodule k V) (f : V →ₗ[k] W) (into : ∀ x y, D (f x) y ∈ S) :
    finrank k (LinearMap.range f) ≤ Fintype.card (Pairs (finrank k S)) := by
  refine bound (D.comp (LinearMap.range f).subtype) (fun t h => Subtype.ext (faith t.val h))
    nd ba (fun t => sym t.val) (fun t => alt t.val) S ?_
  intro t y
  obtain ⟨x,hx⟩ := t.2
  change D t.val y ∈ S
  rw [← hx]
  exact into x y

end Image

/-- If all residual brackets with a fixed v act into S, their dimension
is bounded by the number of alternating coordinates on S. -/
theorem orbit_bound (rank : HasRank k L 2) (full : T.Full 8) (ha : a ≠ 0) (v : T.X a)
    (S : Submodule k (T.X a)) (h : ∀ x y, C.actionN a (C.K ha v x) y ∈ S) :
    finrank k (C.orbit v) ≤ Fintype.card (Pairs (finrank k S)) := by
  have alt (t : C.N) (x : T.X a) : C.B (C.actionN a t x) x = 0 := by
    rw [C.actionN_val,C.action_alt rank full ha t.val.2 x.2]
  rw [← C.rank_Kmap rank full ha]
  exact Image.bound_sub (C.actionN a) (C.action_faith rank full ha) (C.forms.nd a ha)
    (C.forms.alt _ ha) (C.action_sym ha) alt S (C.Kmap ha v) h

theorem U₀_lower (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0) :
    3 ≤ finrank k (C.U₀ a) := by
  obtain ⟨v,nv,hv⟩ := C.second_vector rank full hn ha
  have sub := (C.orbit_le v _).mpr hv
  by_contra! h
  have le : finrank k (C.orbit v) ≤ 2 := (Submodule.finrank_mono sub).trans (by omega)
  have into (x y : T.X a) : C.actionN a (C.K ha v x) y ∈ C.U₀ a :=
    ⟨C.K_image_U rank full ha (sub.trans inf_le_left) le x y,C.action_orth ha _ y⟩
  have small : ∀ d : ℕ, d ≤ 2 → Fintype.card (Pairs d) ≤ 1 := by
    intro d hd; interval_cases d <;> decide
  have one := (C.orbit_bound rank full ha v _ into).trans (small _ (by omega))
  have close (x y : T.X a) : C.actionN a (C.K ha v x) y ∈ C.orbit v := by
    by_contra out
    have g := C.K_two_steps rank full ha out le_rfl le_top (Submodule.mem_top) (Submodule.mem_top)
    rw [finrank_top] at g
    have r := (C.Kmap ha v).finrank_range_add_finrank_ker
    rw [C.rank_Kmap rank full ha] at r
    omega
  have zero : ∀ d : ℕ, d ≤ 1 → Fintype.card (Pairs d) = 0 := by
    intro d hd; interval_cases d <;> decide
  have z := C.orbit_bound rank full ha v _ close
  rw [zero _ one] at z
  have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero z)
  exact nv ((C.mem_U v).mpr fun n => (C.orbit_le v ⊥).mp bot.le n)

theorem U_isotropic (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0) :
    C.U a ≤ (C.B.restrict (T.X a)).orthogonal (C.U a) := by
  have low := C.U₀_lower rank full hn ha
  have high := C.U_upper rank full hn ha
  intro x hx y hy
  change C.B y.val x.val = 0
  by_contra h
  let S := C.U₀ a ⊔ Submodule.span k {x}
  have l : C.U₀ a < S := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro le
    have g : x ∈ C.U₀ a := le (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    exact h (g.2 y hy)
  have m : S < C.U a := by
    refine lt_of_le_not_ge (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) ?_
    intro le
    obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (le hy)
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    apply h
    rw [← e,Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,LinearMap.add_apply,
      map_smul,LinearMap.smul_apply,show C.B x x = 0 from C.forms.alt a ha x,smul_zero,add_zero,C.sym]
    exact hu.2 x hx
  have g := Submodule.finrank_lt_finrank_of_lt l
  have f := Submodule.finrank_lt_finrank_of_lt m
  omega

theorem U_dim (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0) :
    finrank k (C.U a) = 3 ∨ finrank k (C.U a) = 4 := by
  have low := (C.U₀_lower rank full hn ha).trans
    (Submodule.finrank_mono (show C.U₀ a ≤ C.U a from inf_le_left))
  have high := C.U_upper rank full hn ha
  omega

theorem products_zero_four (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (four : finrank k (C.U a) = 4) (z n : C.N) (x : T.X a) :
    C.actionN a z (C.actionN a n x) = 0 := by
  have d := LinearMap.BilinForm.finrank_add_finrank_orthogonal (C.forms.alt _ ha).isRefl (C.U a)
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot (C.forms.nd _ ha),inf_bot_eq,finrank_bot,add_zero,
    show finrank k (T.X a) = 8 from full.2 a ha] at d
  have eq : C.U a = (C.forms.B.restrict (T.X a)).orthogonal (C.U a) := by
    by_contra ne
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (C.U_isotropic rank full hn ha) ne)
    change finrank k (C.U a) < finrank k ((C.forms.B.restrict (T.X a)).orthogonal (C.U a)) at this
    omega
  apply (C.mem_U _).mp _ z
  rw [eq]
  exact C.action_orth ha n x

end LieCharTwo.Frame.Characters
