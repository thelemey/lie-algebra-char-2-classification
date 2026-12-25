import LieCharTwo.DerivedN

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters) {a b c : Index 2}
  [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [IsAlgClosed k]

/-- Image of the restriction to the orthogonal complement of U. -/
def planeImage (a : Index 2) (z : C.N) := (C.perp a).map (C.actionN a z)

omit [LieAlgebra.IsSimple k L] [IsAlgClosed k] [FiniteDimensional k L] [CharP k 2] in
theorem subspace_rank {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (D : End k V) (S : Submodule k V) :
    finrank k (S.map D) + finrank k (S ⊓ LinearMap.ker D : Submodule k V) = finrank k S := by
  have d := (D.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at d
  have e : LinearMap.ker (D.domRestrict S) = (S ⊓ LinearMap.ker D).comap S.subtype := by
    ext x; exact ⟨fun h => ⟨x.2,h⟩,fun h => h.2⟩
  rw [e,(Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at d
  exact d

theorem central_plane (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) {z : C.N} (hz : z ∈ C.centralN) {x : T.X a}
    (nx : C.actionN a z x ∉ C.U a) : finrank k (C.planeImage a z) = 2 ∧
      C.perp a ⊓ LinearMap.ker (C.actionN a z) = C.U a := by
  have sub : C.orbit (C.actionN a z x) ≤ C.planeImage a z := by
    rw [C.orbit_le]
    exact fun n => ⟨_,C.action_perp ha n x,C.central_commute hz n x⟩
  have lo := (C.orbit_ge_two rank full ha nx).trans (Submodule.finrank_mono sub)
  have le : C.U a ≤ C.perp a ⊓ LinearMap.ker (C.actionN a z) :=
    le_inf (C.U_isotropic rank full hn ha) (fun u hu => (C.mem_U u).mp hu z)
  have h := Submodule.finrank_mono le
  have d := subspace_rank (C.actionN a z) (C.perp a)
  rw [C.perp_dim full ha three] at d
  unfold planeImage at lo ⊢
  refine ⟨by omega,?_⟩
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

omit [IsAlgClosed k] in
theorem into_U_iff (ha : a ≠ 0) (z : C.N) :
    z ∈ C.intoN (C.U a) ↔ ∀ u ∈ C.perp a, C.actionN a z u = 0 := by
  constructor
  · intro h u hu
    apply (C.forms.nd a ha).1
    intro x
    change C.B (C.actionN a z u) x = 0
    rw [C.action_sym ha]
    exact hu _ (h x)
  · intro h x
    rw [← C.perp_perp ha]
    intro u hu
    change C.B u (C.actionN a z x) = 0
    rw [C.sym,C.action_sym ha,h u hu]; simp

omit [IsAlgClosed k] in
theorem central_spread (ha : a ≠ 0) {z : C.N} (hz : z ∈ C.centralN)
    (ker : C.perp a ⊓ LinearMap.ker (C.actionN a z) = C.U a) (n : C.N) (y : T.X a) (hy : y ∈ C.perp a) :
    C.actionN a n y ∈ C.planeImage a z := by
  let S := C.U a ⊔ LinearMap.range (C.actionN a z)
  have sub : (C.B.restrict (T.X a)).orthogonal S ≤ C.U a := by
    intro v hv
    rw [← ker]
    refine ⟨fun u hu => hv u (Submodule.mem_sup_left hu),?_⟩
    apply (C.forms.nd a ha).1
    intro u
    change C.B (C.actionN a z v) u = 0
    rw [C.action_sym ha]
    exact hv _ (Submodule.mem_sup_right ⟨u,rfl⟩)
  have mem : y ∈ S := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal (C.forms.nd a ha) (C.forms.alt _ ha).isRefl S]
    exact fun v hv => hy _ (sub hv)
  obtain ⟨u,hu,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp mem
  rw [map_add,(C.mem_U u).mp hu n,zero_add]
  exact ⟨_,C.action_perp ha n w,C.central_commute hz n w⟩

theorem central_forces_abelian (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) {z : C.N} (hz : z ∈ C.centralN) {x : T.X a}
    (nx : C.actionN a z x ∉ C.U a) : C.centralN = ⊤ := by
  obtain ⟨d,h⟩ := C.central_plane rank full hn ha three hz nx
  have le := C.derived_into rank full ha (C.central_spread ha hz h)
  have b := C.intoN_dim rank full ha (C.planeImage a z)
  rw [d] at b
  exact C.derived_small rank full ((Submodule.finrank_mono le).trans (b.trans (by decide)))

omit [LieAlgebra.IsSimple k L] [FiniteDimensional k L] [CharP k 2] in
/-- An eigenvector on the common image gives a nontrivial singular member
of a pencil of maps, without choosing coordinates on the quotient. -/
theorem pencil_vector {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Nontrivial W] (f g : V →ₗ[k] W) (hf : Function.Surjective f) :
    ∃ (r : k) (v : V), f v ≠ 0 ∧ g v = r • f v := by
  obtain ⟨i,hi⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue (g.comp i)
  obtain ⟨w,hw⟩ := hr.exists_hasEigenvector
  have e : f (i w) = w := DFunLike.congr_fun hi w
  refine ⟨r,i w,by rw [e]; exact hw.2,?_⟩
  rw [e]
  exact Module.End.mem_eigenspace_iff.mp hw.1

theorem central_proportional (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) {z : C.N} (hz : z ∈ C.centralN) {x : T.X a}
    (nx : C.actionN a z x ∉ C.U a) (n : C.N) :
    ∃ r : k, ∀ u ∈ C.perp a, C.actionN a n u = r • C.actionN a z u := by
  obtain ⟨d,h⟩ := C.central_plane rank full hn ha three hz nx
  let V := C.perp a
  let R := C.planeImage a z
  have : Nontrivial R := Module.finrank_pos_iff.mp (by change 0 < finrank k (C.planeImage a z); omega)
  let f : V →ₗ[k] R := ((C.actionN a z).domRestrict V).codRestrict R (fun v => ⟨v.val,v.2,rfl⟩)
  let g : V →ₗ[k] R := ((C.actionN a n).domRestrict V).codRestrict R
    (fun v => C.central_spread ha hz h n v.val v.2)
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨u,hu,e⟩ := w.2
    exact ⟨⟨u,hu⟩,Subtype.ext e⟩
  obtain ⟨r,v,nv,e⟩ := pencil_vector f g onto
  refine ⟨r,?_⟩
  have inside : n - r • z ∈ C.intoN (C.U a) := by
    by_contra out
    change ¬ ∀ t, C.actionN a (n - r • z) t ∈ C.U a at out
    push Not at out
    obtain ⟨t,nt⟩ := out
    have cent : n - r • z ∈ C.centralN := by rw [C.central_forces_abelian rank full hn ha three hz nx]; trivial
    have ker := (C.central_plane rank full hn ha three cent nt).2
    have kill : C.actionN a (n - r • z) v.val = 0 := by
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
      exact congrArg Subtype.val e
    have u : v.val ∈ C.U a := by rw [← ker]; exact ⟨v.2,kill⟩
    exact nv (Subtype.ext ((C.mem_U _).mp u z))
  intro u hu
  have k := (C.into_U_iff ha _).mp inside u hu
  rwa [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero] at k

theorem central_eq (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) : C.centralN = C.intoN (C.U a) := by
  apply le_antisymm
  · intro z hz x
    by_contra nx
    let v := C.actionN a z x
    have low := C.orbit_ge_two rank full ha nx
    have sub : C.orbit v ≤ Submodule.span k {C.actionN a z v} := by
      rw [C.orbit_le]
      intro n
      obtain ⟨r,h⟩ := C.central_proportional rank full hn ha three hz nx n
      exact Submodule.mem_span_singleton.mpr ⟨r,(h v (C.action_perp ha z x)).symm⟩
    have bound : finrank k (C.orbit v) ≤ 1 := (Submodule.finrank_mono sub).trans
      (by simpa using finrank_span_le_card (R := k) ({C.actionN a z v} : Set (T.X a)))
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (low.trans bound)
  · intro z hz
    rw [C.central_iff]
    intro n
    apply C.action_faith rank full ha
    intro x
    rw [C.action_comm,(C.into_U_iff ha _).mp hz _ (C.action_perp ha n x),
      (C.mem_U _).mp (hz x) n,add_zero]

theorem three_dims (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    (three : finrank k (C.U a) = 3) : C.derivedN = C.centralN ∧ finrank k C.centralN = 3 ∧
      finrank k C.N = 6 := by
  have sub : C.derivedN ≤ C.centralN := by
    rw [C.central_eq rank full hn ha three]
    exact C.derived_into rank full ha (fun z _ hx => C.perp_to_U rank full hn ha three z hx)
  have high : finrank k C.centralN ≤ 3 := by
    rw [C.central_eq rank full hn ha three]
    have le := C.intoN_dim rank full ha (C.U a)
    rw [three] at le
    exact le.trans (by decide)
  have low : 3 ≤ finrank k C.derivedN := by
    by_contra! h
    rw [C.derived_small rank full (by omega),finrank_top] at high
    have := C.N_ge_four rank full hn
    omega
  have le := Submodule.finrank_mono sub
  have d := C.dim_central rank full
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (by omega),by omega,by omega⟩

/-- Note 24 (2), simultaneously on all three root spaces. -/
theorem central_products_zero (rank : HasRank k L 2) (full : T.Full 8) (hn : C.N ≠ ⊥) (ha : a ≠ 0)
    {z : C.N} (hz : z ∈ C.centralN) (n : C.N) (x : T.X a) : C.actionN a z (C.actionN a n x) = 0 := by
  rcases C.U_dim rank full hn ha with three | four
  · rw [C.central_eq rank full hn ha three] at hz
    exact (C.into_U_iff ha z).mp hz _ (C.action_perp ha n x)
  exact C.products_zero_four rank full hn ha four z n x

end LieCharTwo.Frame.Characters
