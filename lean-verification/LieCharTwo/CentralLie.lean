import LieCharTwo.CentralClifford

namespace LieCharTwo.CentralLie

open Module LinearMap PencilElimination
open scoped Classical

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  (X U K : Submodule k L) (f : L)

def Stable (U : Submodule k L) (a : L) := ∀ y ∈ U, ⁅a,y⁆ ∈ U

noncomputable def act (a : L) : End k U :=
  if h : Stable U a then (LieAlgebra.ad k L a).restrict h else 0

omit [CharP k 2] in
theorem val {a : L} (h : Stable U a) (y : U) : (act U a y : L) = ⁅a,(y : L)⁆ := by
  rw [act,dite_eq_left h]
  rfl

def rep (h : ∀ a ∈ U, Stable K a) : U →ₗ[k] End k K :=
  LinearMap.mk₂ k (fun a y => ⟨⁅(a : L),(y : L)⁆,h _ a.property _ y.property⟩)
    (by intros; ext; simp [add_lie]) (by intros; ext; simp [smul_lie])
    (by intros; ext; simp [lie_add]) (by intros; ext; simp [lie_smul])

def pairing (p : L →ₗ[k] k) (t : k) : LinearMap.BilinForm k U :=
  LinearMap.mk₂ k (fun a b => t * p ⁅(a : L),(b : L)⁆)
    (by intros; simp [add_lie,mul_add]) (by intros; simp [smul_lie,mul_left_comm])
    (by intros; simp [lie_add,mul_add]) (by intros; simp [lie_smul,mul_left_comm])

variable (into : ∀ a ∈ U, Stable K a) (span : ∀ a ∈ U, ∀ b ∈ U, ⁅a,b⁆ ∈ k ∙ f)
  (p : L →ₗ[k] k) (pf : p f = 1) (t : k) (nt : t ≠ 0)

omit [CharP k 2] in
include span pf in
theorem bracket (a b : U) : ⁅(a : L),(b : L)⁆ = p ⁅(a : L),(b : L)⁆ • f := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (span _ a.property _ b.property)
  rw [← hc,map_smul,pf,smul_eq_mul,mul_one]

omit [CharP k 2] in
include span pf in
theorem weyl (eig : ∀ y ∈ K, ⁅f,y⁆ = t • y) (a b : U) (y : K) :
    rep U K into a (rep U K into b y) = rep U K into b (rep U K into a y) + pairing U p t a b • y := by
  apply Subtype.ext
  change ⁅(a : L),⁅(b : L),(y : L)⁆⁆ = ⁅(b : L),⁅(a : L),(y : L)⁆⁆ + (t * p ⁅(a : L),(b : L)⁆) • (y : L)
  rw [leibniz_lie,bracket U f span p pf a b,smul_lie,eig _ y.property,smul_smul,mul_comm,add_comm,map_smul,pf,smul_eq_mul,mul_one]

omit [CharP k 2] in
theorem functional (nf : f ≠ 0) : ∃ p : L →ₗ[k] k, p f = 1 := by
  let e := LinearEquiv.toSpanNonzeroSingleton k L f nf
  obtain ⟨p,hp⟩ := LinearMap.exists_extend e.symm.toLinearMap
  have t := LinearMap.congr_fun hp (e 1)
  exact ⟨p,by simpa [e] using t.trans (e.symm_apply_apply 1)⟩

include span pf nt in
theorem regular (rad : ∀ a ∈ U, (∀ b ∈ U, ⁅b,a⁆ = 0) → a = 0) :
    (pairing U p t).Nondegenerate ∧ ∀ a b, pairing U p t a b = pairing U p t b a := by
  have s (a b : U) : pairing U p t a b = pairing U p t b a := by
    change t * p ⁅(a : L),(b : L)⁆ = t * p ⁅(b : L),(a : L)⁆
    rw [← lie_skew,map_neg,neg_eq_of_add_eq_zero_right (twice (k := k) _)]
  have r (a : U) (h : ∀ b, pairing U p t b a = 0) : a = 0 := by
    apply Subtype.ext
    apply rad _ a.property
    intro b hb
    have z : t * p ⁅b,(a : L)⁆ = 0 := h ⟨b,hb⟩
    exact (bracket U f span p pf ⟨b,hb⟩ a).trans (by rw [(mul_eq_zero.mp z).resolve_left nt,zero_smul])
  exact ⟨⟨fun a h => r a (fun b => (s b a).trans (h b)),r⟩,s⟩

include span pf in
theorem adjoint (d : L) (hd : Stable U d) (df : ⁅d,f⁆ = 0) (a b : U) :
    pairing U p t (act U d a) b = pairing U p t a (act U d b) := by
  have e : ⁅d,⁅(a : L),(b : L)⁆⁆ = 0 := by rw [bracket U f span p pf a b,lie_smul,df,smul_zero]
  rw [leibniz_lie] at e
  change t * p ⁅(act U d a : L),(b : L)⁆ = t * p ⁅(a : L),(act U d b : L)⁆
  rw [val U hd,val U hd,← neg_eq_of_add_eq_zero_right e,neg_eq_of_add_eq_zero_right (twice (k := k) _)]

omit [CharP k 2] in
theorem lift (d : L) (dk : Stable K d) (a b : U) (h : ⁅d,(a : L)⁆ = (b : L)) (y : K) :
    act K d (rep U K into a y) = rep U K into a (act K d y) + rep U K into b y := by
  apply Subtype.ext
  rw [val K dk,Submodule.coe_add]
  change ⁅d,⁅(a : L),(y : L)⁆⁆ = ⁅(a : L),(act K d y : L)⁆ + ⁅(b : L),(y : L)⁆
  rw [val K dk,leibniz_lie,h,add_comm]

variable [FiniteDimensional k L] [IsAlgClosed k]

set_option maxHeartbeats 800000 in
include span into nt in
theorem exclude (B : LinearMap.BilinForm k X) (N : End k X)
    (nd : B.Nondegenerate) (sym : ∀ a b, B a b = B b a)
    (adj : ∀ a b, B (N a) b = B a (N b)) (sq : ∀ a, N (N a) = 0)
    (x : X) (nx : x ≠ 0) (hx : N x = 0)
    (rk : 2 < finrank k (range N) ∨ (x ∉ range N ∧ N ≠ 0))
    (dim : finrank k X = 8) (du : finrank k U = 8) (dv : finrank k K = 16)
    (nf : f ≠ 0) (eig : ∀ y ∈ K, ⁅f,y⁆ = t • y)
    (rad : ∀ a ∈ U, (∀ b ∈ U, ⁅b,a⁆ = 0) → a = 0)
    (h : L) (hk : Stable K h) (hu : ∀ u ∈ U, ⁅h,u⁆ = u) (hh : ∀ a ∈ X, ⁅h,a⁆ = 0)
    (q : X → k) (squares : ∀ a : X, ∀ u ∈ U, ⁅(a : L),⁅(a : L),u⁆⁆ = q a • u)
    (comm : ∀ a b : X, ∀ u ∈ U, ⁅⁅(a : L),(b : L)⁆,u⁆ = B a b • u)
    (stab : ∀ a : X, B x a = 0 → ⁅(a : L),f⁆ = 0 ∧ Stable U a ∧ Stable K a)
    (nz : ∀ a b : X, B a b = 0 → B (N a) b ≠ 0 → ∃ z : k, z ≠ 0 ∧
      ∀ y ∈ K, ⁅⁅(a : L),(b : L)⁆,y⁆ = z • y) : False := by
  obtain ⟨p,hp⟩ := functional (k := k) f nf
  obtain ⟨jn,js⟩ := regular U f span p hp t nt rad
  refine CentralClifford.exclude B N nd sym adj sq x nx hx rk dim du dv (pairing U p t) jn js
    (rep U K into) (weyl U K f into span p hp t eig) (fun a => act U (a : L)) q
    (fun a ha => adjoint U f span p hp t _ (stab a ha).2.1 (stab a ha).1) ?_ ?_ ?_
  · intro a ha u
    apply Subtype.ext
    rw [val U (stab a ha).2.1,val U (stab a ha).2.1]
    exact squares a _ u.property
  · intro a b ha hb u
    apply Subtype.ext
    rw [Submodule.coe_add,val U (stab a ha).2.1,val U (stab b hb).2.1,
      val U (stab b hb).2.1,val U (stab a ha).2.1,leibniz_lie,add_assoc,twice (k := k),add_zero]
    exact comm a b _ u.property
  intro a b ha hb ab ne s
  obtain ⟨z,hz,hzy⟩ := nz a b ab ne
  have sk : Stable K ((a : L) + s • h) := by
    intro y hy
    rw [add_lie,smul_lie]
    exact K.add_mem ((stab a ha).2.2 _ hy) (K.smul_mem _ (hk _ hy))
  refine ⟨act K ((a : L) + s • h),act K b,z,hz,fun u y => lift U K into _ sk _ _ ?_ y,
    fun u y => lift U K into _ (stab b hb).2.2 _ _ (val U (stab b hb).2.1 u).symm y,?_⟩
  · rw [add_lie,smul_lie,hu _ u.property,Submodule.coe_add,val U (stab a ha).2.1]
    rfl
  intro y
  apply Subtype.ext
  rw [Submodule.coe_add,val K sk,val K (stab b hb).2.2,val K (stab b hb).2.2,val K sk,
    leibniz_lie,add_lie (a : L) _ (b : L),smul_lie,hh _ b.property,smul_zero,add_zero,hzy _ y.property,add_comm]
  rfl

end LieCharTwo.CentralLie
