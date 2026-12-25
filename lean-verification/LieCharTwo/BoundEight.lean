import LieCharTwo.Alternating

namespace LieCharTwo
open Module LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- A triangular pairing with ones on its diagonal certifies a basis. -/
theorem triangular_independent {n : ℕ} (v : Fin n → V) (f : Fin n → Module.Dual k V)
    (h : ∀ i j, i ≤ j → f j (v i) = if i = j then 1 else 0) : LinearIndependent k v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let S := Finset.univ.filter fun j => g j ≠ 0
  have ne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.max' ne
  have nj : g j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have e := congrArg (f j) hg
  rw [map_sum,map_zero,Finset.sum_eq_single j] at e
  · exact nj (by simpa [h j j le_rfl] using e)
  · intro l hl lj
    by_cases z : g l = 0
    · simp [z]
    have le : l ≤ j := S.le_max' l (Finset.mem_filter.mpr ⟨hl,z⟩)
    rw [map_smul,h l j le,ite_eq_right lj,smul_zero]
  · simp

/-- With the second half of a flag basis in reverse order, the free
coefficients of an alternating action lie strictly past the antidiagonal. -/
abbrev Upper8 := {p : Fin 8 × Fin 8 // p.1 < p.2 ∧ 7 < p.1.val + p.2.val}

theorem upper_card : Fintype.card Upper8 = 12 := by decide

theorem flag_basis_eight {ι : Type*} {N : ι → End k V} {B : LinearMap.BilinForm k V}
    (h : StrictFamily N) (ha : B.IsAlt) (hb : B.Nondegenerate)
    (hs : ∀ t x y, B (N t x) y = B x (N t y)) (sym : ∀ x y, B x y = B y x)
    (dim : finrank k V = 8) : ∃ v : Fin 8 → V, Submodule.span k (Set.range v) = ⊤ ∧
      ∀ t i j, i.val + j.val ≤ 7 → B (N t (v i)) (v j) = 0 := by
  obtain ⟨U,e,f,_,iso,stable,he,hf⟩ := h.flag ha hb hs 4 (by omega)
  let v (i : Fin 8) := if hi : i.val < 4 then e ⟨i.val,hi⟩ else f ⟨7-i.val,by omega⟩
  let w (j : Fin 8) := if hj : j.val < 4 then f ⟨j.val,hj⟩ else e ⟨7-j.val,by omega⟩
  have orth (i j) : B (e i) (e j) = 0 := iso (he j) _ (he i)
  refine ⟨v,?_,?_⟩
  · apply LinearIndependent.span_eq_top_of_card_eq_finrank _ (by simp [dim])
    apply triangular_independent v (fun j => B.flip (w j))
    intro i j ij
    change B (v i) (w j) = _
    unfold v w
    split <;> split
    · rw [(hf _ _ (by simp only [Fin.le_def]; omega)).1]; simp only [Fin.ext_iff]
    · rw [orth,ite_eq_right (by omega)]
    · omega
    · rw [sym,(hf _ _ (by simp only [Fin.le_def]; omega)).1]; simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · intro t i j ij
    unfold v
    split <;> split
    · exact iso (he _) _ (stable t _ (he _))
    · exact (hf _ _ (by simp only [Fin.le_def]; omega)).2 t
    · rw [hs,sym]; exact (hf _ _ (by simp only [Fin.le_def]; omega)).2 t
    · omega

omit [FiniteDimensional k V] in
theorem alternating_bound {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (D : W →ₗ[k] End k V) (faith : ∀ t, (∀ x, D t x = 0) → t = 0)
    {B : LinearMap.BilinForm k V} (nd : B.Nondegenerate) (v : Fin 8 → V)
    (span : Submodule.span k (Set.range v) = ⊤)
    (tri : ∀ t i j, i.val + j.val ≤ 7 → B (D t (v i)) (v j) = 0)
    (sym : ∀ t x y, B (D t x) y = B (D t y) x) (alt : ∀ t x, B (D t x) x = 0) :
    finrank k W ≤ 12 := by
  let F : W →ₗ[k] Upper8 → k := LinearMap.pi fun p =>
    (B.flip (v p.val.2)).comp ((LinearMap.applyₗ (v p.val.1)).comp D)
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    have upper (i j : Fin 8) (ij : i < j) : B (D t (v i)) (v j) = 0 := by
      by_cases h : i.val + j.val ≤ 7
      · exact tri t i j h
      exact congrFun ht ⟨(i,j),ij,lt_of_not_ge h⟩
    apply faith t
    have kill : Submodule.span k (Set.range v) ≤ LinearMap.ker (D t) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply nd.1
      have row : Submodule.span k (Set.range v) ≤ LinearMap.ker (B (D t (v i))) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change B (D t (v i)) (v j) = 0
        rcases lt_trichotomy i j with l | rfl | g
        · exact upper i j l
        · exact alt t _
        · exact (sym t _ _).trans (upper j i g)
      exact fun y => row (by rw [span]; trivial : y ∈ _)
    exact fun x => kill (by rw [span]; trivial : x ∈ _)
  simpa only [finrank_pi,upper_card] using finrank_le_finrank_of_injective inj

end LieCharTwo

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- The actual action of N on a root space. -/
def actionN (a : Index 2) : C.N →ₗ[k] End k (T.X a) where
  toFun z := T.move (a := 0) z.val (zero_add a)
  map_add' x y := by
    ext v
    change ad k L (x.val.val + y.val.val) v = ad k L x.val.val v + ad k L y.val.val v
    rw [ad_apply,ad_apply,ad_apply,add_lie]
  map_smul' c x := by
    ext v
    change ad k L (c • x.val.val) v = c • ad k L x.val.val v
    rw [ad_apply,ad_apply,smul_lie]

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k] in
theorem actionN_val (z : C.N) (x : T.X a) : (C.actionN a z x).val = ⁅z.val.val,x.val⁆ :=
  ad_apply _ _

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem actionN_adjust (ha : a ≠ 0) (z : C.N) : C.actionN a z = T.adjust a (C.r a) z.val := by
  rw [adjust,(C.mem_N z.val).mp z.2 a ha,zero_smul,sub_zero]
  rfl

theorem N_le_twelve (rank : HasRank k L 2) (full : T.Full 8) : finrank k C.N ≤ 12 := by
  let p : Index 2 := ![1,0]
  have hp : p ≠ 0 := by decide
  obtain ⟨v,hv,tri⟩ := flag_basis_eight (C.strict p hp) (C.forms.alt p hp) (C.forms.nd p hp)
    (C.forms.selfAdj hp) (fun x y => C.sym x y) (full.2 p hp)
  apply alternating_bound (C.actionN p) _ (C.forms.nd p hp) v hv
  · intro z i j h
    rw [C.actionN_adjust hp]
    exact tri z.val i j h
  · intro z x y
    change C.B (C.actionN p z x) y = C.B (C.actionN p z y) x
    rw [C.actionN_val,C.actionN_val,C.invH hp _ z.val.2 _ x.2 _ y.2,C.sym]
  · intro z x
    change C.B (C.actionN p z x) x = 0
    rw [C.actionN_val,C.action_alt rank full hp z.val.2 x.2]
  · intro z kill
    apply Subtype.ext
    apply C.faithful rank full hp z.2
    intro x hx
    exact (C.actionN_val z ⟨x,hx⟩).symm.trans (congrArg Subtype.val (kill ⟨x,hx⟩))

theorem N_range (rank : HasRank k L 2) (full : T.Full 8) :
    finrank k C.N ∈ ({0,2,4,6,8,10,12} : Finset ℕ) := by
  obtain ⟨m,hm⟩ := C.N_even rank full
  have le := C.N_le_twelve rank full
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

/-- Necessary dimensions at multiplicity eight, with no supplied character data. -/
theorem note23_four (rank : HasRank k L 2) (full : T.Full 8) :
    finrank k L ∈ ({26,28,30,32,34,36,38} : Finset ℕ) := by
  obtain ⟨D,hd,_⟩ := note23_one rank full
  have h := D.N_range rank full
  simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
  omega

end LieCharTwo.Frame.Characters
