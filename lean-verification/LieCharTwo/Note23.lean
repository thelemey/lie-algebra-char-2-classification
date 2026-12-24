import LieCharTwo.Note22

namespace LieCharTwo.Frame.Characters
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 2} (C : T.Characters)

def rho : T.H →ₗ[k] k × k :=
  ((C.r ![1,0]).domRestrict T.H).prod ((C.r ![0,1]).domRestrict T.H)

def N : Submodule k T.H := ker C.rho

variable [LieAlgebra.IsSimple k L]

theorem mem_N (z : T.H) : z ∈ C.N ↔ ∀ a, a ≠ 0 → C.r a z = 0 := by
  let p : Index 2 := ![1,0]
  let q : Index 2 := ![0,1]
  change (C.r p z,C.r q z) = ((0,0) : k × k) ↔ _
  constructor
  · intro h a ha
    obtain ⟨hp,hq⟩ := Prod.mk.inj h
    have cases : ∀ a : Index 2, a ≠ 0 → a = p ∨ a = q ∨ a = p+q := by decide
    rcases cases a ha with rfl | rfl | rfl
    · exact hp
    · exact hq
    · rw [C.add (by decide : p ≠ 0) (by decide : q ≠ 0) (by decide),hp,hq,add_zero]
  · intro h; exact Prod.ext (h p (by decide)) (h q (by decide))

variable [FiniteDimensional k L]

theorem toral_lift (i : Fin 2) : ∃ t : T.H, ad k L t.val = T.op i ∧
    ∀ a, a ≠ 0 → C.r a t = scalar k (a i) := by
  obtain ⟨t,ht⟩ := C.forms.inner i
  have t0 : t ∈ T.H := by
    intro j
    simp only [Pi.zero_apply,map_zero,zero_smul]
    apply simple_ad_injective (k := k)
    rw [← bracket_ad,ht,map_zero]
    ext x; rw [LieDerivation.lie_apply,T.commute,sub_self,LieDerivation.zero_apply]
  refine ⟨⟨t,t0⟩,ht,?_⟩
  intro a ha
  obtain ⟨v,hv,nv,_⟩ := C.common ha
  apply C.unique ha _ hv nv
  rw [← ad_apply (k := k),ht]
  exact hv i

/-- Explicit toral coordinates and uniqueness of the decomposition modulo N. -/
theorem split : ∃ p q : T.H, ad k L p = T.op 0 ∧ ad k L q = T.op 1 ∧
    ∀ (z : T.H) (x y : k), z - (x • p + y • q) ∈ C.N ↔ C.rho z = (x,y) := by
  obtain ⟨p,ep,hp⟩ := C.toral_lift 0
  obtain ⟨q,eq,hq⟩ := C.toral_lift 1
  have val (t : T.H) (i : Fin 2) (h : ∀ a, a ≠ 0 → C.r a t = scalar k (a i)) :
      C.rho t = (scalar k (![1,0] i),scalar k (![0,1] i)) :=
    Prod.ext (h ![1,0] (by decide)) (h ![0,1] (by decide))
  refine ⟨p,q,ep,eq,?_⟩
  intro z x y
  have e : C.rho (x • p + y • q) = (x,y) := by
    rw [map_add,map_smul,map_smul,val _ _ hp,val _ _ hq]
    ext <;> simp
  rw [N,mem_ker,map_sub,e,sub_eq_zero]

theorem rho_onto : Function.Surjective C.rho := by
  obtain ⟨p,q,_,_,e⟩ := C.split
  rintro ⟨x,y⟩
  exact ⟨_,(e (x • p + y • q) x y).mp (by rw [sub_self]; exact C.N.zero_mem)⟩

theorem dim_at_eight (h : T.Full 8) : finrank k L = 26 + finrank k C.N := by
  have e := T.dim_full h
  have d := C.rho.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr C.rho_onto,finrank_top,finrank_prod,finrank_self] at d
  unfold N
  norm_num at e
  omega

variable [IsAlgClosed k]

/-- Note 23, §1. The kernel on any one root space vanishes at multiplicity eight. -/
theorem faithful (rank : HasRank k L 2) (full : T.Full 8) {a : Index 2} (ha : a ≠ 0)
    {z : T.H} (hz : z ∈ C.N) (kill : ∀ x ∈ T.X a, ⁅z.val,x⁆ = 0) : z = 0 := by
  obtain ⟨b,hb,ab⟩ := (by decide : ∀ i : Index 2, ∃ j, j ≠ 0 ∧ i ≠ j) a
  let c := a+b
  have hc : c ≠ 0 := (by decide : ∀ i j : Index 2, i ≠ j → i+j ≠ 0) a b ab
  have f : a+c = b := (by decide : ∀ i j : Index 2, i+(i+j) = j) a b
  let U : Submodule k (T.X b × T.X c) :=
    (ker (T.move (a := 0) z (zero_add b))).prod (ker (T.move (a := 0) z (zero_add c)))
  have mem (w : T.X b × T.X c) : w ∈ U ↔ ⁅z.val,w.1.val⁆ = 0 ∧ ⁅z.val,w.2.val⁆ = 0 := by
    change (T.move (a := 0) z (zero_add b) w.1 = 0 ∧ T.move (a := 0) z (zero_add c) w.2 = 0) ↔ _
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change (ad k L z w.1 = 0 ∧ ad k L z w.2 = 0) ↔ _
    rw [ad_apply,ad_apply]
  have stable (x : T.X a) (w : T.X b × T.X c) (hw : w ∈ U) : T.offDiag x (rfl : a+b=c) f w ∈ U := by
    obtain ⟨v,u⟩ := (mem w).mp hw
    apply (mem _).mpr
    change ⁅z.val,ad k L x w.2⁆ = 0 ∧ ⁅z.val,ad k L x w.1⁆ = 0
    simp only [ad_apply,leibniz_lie z.val x.val,kill x x.2,v,u,zero_lie,lie_zero,add_zero,and_self]
  rcases T.extreme rank full ha hb hc rfl f U stable with bot | top
  · obtain ⟨v,hv,nv,g⟩ := C.common hb
    have h : ((⟨v,hv⟩ : T.X b),(0 : T.X c)) ∈ U := by
      apply (mem _).mpr
      change ⁅z.val,v⁆ = 0 ∧ ⁅z.val,(0 : L)⁆ = 0
      rw [g z,(C.mem_N z).mp hz b hb,zero_smul,lie_zero]; trivial
    rw [bot] at h
    have e : ((⟨v,hv⟩ : T.X b),(0 : T.X c)) = 0 := h
    exact (nv (congrArg (fun w : T.X b × T.X c => w.1.val) e)).elim
  · apply Subtype.ext
    apply odd_faithful _ (T.two_generate ha hb ab)
    intro w hw
    obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp hw
    have m : ((⟨u,hu⟩ : T.X b),(0 : T.X c)) ∈ U := by rw [top]; trivial
    rw [lie_add,kill v hv,zero_add]
    exact ((mem _).mp m).1

theorem nil_iff (rank : HasRank k L 2) (z : T.H) :
    IsNilpotent (ad k L z.val).toLinearMap ↔ z ∈ C.N := by
  rw [C.mem_N]
  constructor
  · rintro ⟨m,hm⟩ a ha
    obtain ⟨v,_,nv,e⟩ := C.common ha
    let D : End k L := (ad k L z.val).toLinearMap
    have pow (i : ℕ) : (D^i) v = C.r a z ^ i • v := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,map_smul,show D v = _ from (ad_apply _ _).trans (e z),
          smul_smul,pow_succ]
    have p := pow m
    rw [show D^m = 0 from hm,LinearMap.zero_apply] at p
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp p.symm).resolve_right nv)
  · intro h
    apply Wall.nil_of_root_spectrum rank z.2
    intro b hb v hv nv c e
    exact (C.unique hb z hv nv e).symm.trans (h b hb)

/-- No character data need be assumed in the extremal case. -/
theorem note23_one (rank : HasRank k L 2) (full : T.Full 8) :
    ∃ B : T.Characters, finrank k L = 26 + finrank k B.N ∧
      (∀ z : T.H, IsNilpotent (ad k L z.val).toLinearMap ↔ z ∈ B.N) ∧
      ∀ a, a ≠ 0 → ∀ z ∈ B.N, (∀ x ∈ T.X a, ⁅z.val,x⁆ = 0) → z = 0 := by
  have act := (T.active_iff_restricted rank).mpr ((T.restricted_iff_big rank full).mpr (by decide))
  obtain ⟨B⟩ := characters_of_sections rank (T.singular_sections rank) act
  exact ⟨B,B.dim_at_eight full,B.nil_iff rank,fun _ ha _ hz => B.faithful rank full ha hz⟩

end LieCharTwo.Frame.Characters
