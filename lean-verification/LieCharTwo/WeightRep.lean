import LieCharTwo.WeightWedge
import LieCharTwo.SymplecticSix

namespace LieCharTwo.WeightRep

open Module LinearMap AxisSections GlobalThin EvenCentral
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i a b : Index n} {r : Index n → k} {t x y : L}
  {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]

open WeightReading
variable (q : Chart T i r t E) (j : J r) (ha : r a = 1) (u v : E)
open WeightPair
open WeightOuter WeightWedge SymplecticFour SymplecticSix

variable {w : L} (d : WeightLabel.Label q j w) (f : SymplecticFour.Frame (B q j))
  (l : J r) {D F : End k E}

local notation "β" => B q j
local notation "τ" => SymplecticFour.tau β f

structure Rep (l : J r) (D : End k E) (x : L) : Prop where
  inside : x ∈ GlobalStab.plane T i l.val
  act : ∀ u, ⁅x,q.Z i u⁆ = q.Z (l.val+i) (D u)

def Edge (w : L) (f : SymplecticFour.Frame β) (l : J r) (D : End k E) (x : L) : Prop :=
  ∀ m n : J r, n.val = m.val+l.val → ⁅q.s m,x⁆ = (q.χ n.val w / q.χ l.val w * SymplecticFour.tau β f D) • q.s n

include d in
theorem realize (hd : D ∈ operators β) : ∃ x, Rep q l D x ∧ Edge q j w f l D x := by
  rw [← SymplecticSix.span β (nondeg q j) q.dim] at hd
  induction hd using Submodule.span_induction with
  | mem D g =>
    obtain ⟨u,v,rfl⟩ := g
    refine ⟨(q.χ l.val w)⁻¹ • cross q l i u v,
      ⟨Submodule.smul_mem _ _ (inside q l q.h.axis u v),fun z => ?_⟩,fun m n e => ?_⟩
    · rw [smul_lie,action q l q.h.axis,d.scale l,d.scale l,← smul_smul,← smul_smul,← smul_add,
        map_smul,smul_smul,inv_mul_cancel₀ (d.nz l),one_smul,SymplecticFour.apply]
    rw [lie_smul,coefficient q l q.h.axis u v m n e,smul_smul,d.scale,
      SymplecticFour.trace β (alternating q j) (sym q j) q.dim f,div_eq_mul_inv,← mul_assoc,
      mul_comm _ (q.χ n.val w)]
  | zero =>
    exact ⟨0,⟨Submodule.zero_mem _,fun u => by simp⟩,by intro m n e; simp⟩
  | add D F _ _ a b =>
    obtain ⟨x,g,s⟩ := a
    obtain ⟨y,h,t⟩ := b
    refine ⟨x+y,⟨Submodule.add_mem _ g.inside h.inside,fun u => ?_⟩,fun m n e => ?_⟩
    · rw [add_lie,g.act,h.act,LinearMap.add_apply,map_add]
    rw [lie_add,s m n e,t m n e,map_add,mul_add,add_smul]
  | smul c D _ a =>
    obtain ⟨x,g,s⟩ := a
    refine ⟨c • x,⟨Submodule.smul_mem _ c g.inside,fun u => ?_⟩,fun m n e => ?_⟩
    · rw [smul_lie,g.act,LinearMap.smul_apply,map_smul]
    rw [lie_smul,s m n e,smul_smul,map_smul,smul_eq_mul,mul_left_comm]

theorem unique (hx : Rep q l D x) (hy : Rep q l D y) : ∃ c : k, x - y = c • q.s l := by
  apply faithful q l q.h.axis (Submodule.sub_mem _ hx.inside hy.inside)
  intro u
  rw [sub_lie,hx.act,hy.act,sub_self]

include d in
theorem edge (hd : D ∈ operators β) (hy : Rep q l D y) : Edge q j w f l D y := by
  obtain ⟨x,hx,c⟩ := realize q j d f l hd
  intro m n e
  obtain ⟨a,u⟩ := unique q l hx hy
  have t : ⁅q.s m,x-y⁆ = 0 := by rw [u,lie_smul,uu,smul_zero]
  rw [lie_sub,sub_eq_zero,c m n e] at t
  exact t.symm

theorem complete (hy : y ∈ GlobalStab.plane T i l.val) : ∃! D : End k E, D ∈ operators β ∧ Rep q l D y := by
  obtain ⟨w,d⟩ := WeightLabel.label q j
  obtain ⟨f⟩ := SymplecticFour.make β (nondeg q j) (alternating q j) (sym q j) q.dim
  let R := rho q l i
  let A : operators β →ₗ[k] E →ₗ[k] L :=
    { toFun := fun D => (q.Z (l.val+i)).comp D.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have ai : Function.Injective A := by
    intro D F e
    exact Subtype.ext (LinearMap.ext fun u => q.inj _ (LinearMap.congr_fun e u))
  have eq : range A = range R := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨D,rfl⟩
      obtain ⟨x,hx,_⟩ := realize q j d f l D.property
      exact ⟨⟨x,hx.inside⟩,LinearMap.ext hx.act⟩
    rw [LinearMap.finrank_range_of_inj ai,SymplecticSix.size β (nondeg q j) q.dim]
    have r₀ := R.finrank_range_add_finrank_ker
    have g : ker R = k ∙ (⟨q.s l,member q l⟩ : GlobalStab.plane T i l.val) :=
      WeightWedge.kernel q l q.h.axis
    have h := (GlobalDimensions.even q.h _ l.property.1 l.property.2).1
    rw [GlobalMember.middle,if_neg l.property.1] at h
    rw [g,finrank_span_singleton (fun e => nz q l (congrArg Subtype.val e)),h] at r₀
    omega
  obtain ⟨D,e⟩ := (show R ⟨y,hy⟩ ∈ range A by rw [eq]; exact mem_range_self R _)
  refine ⟨D.val,⟨D.property,hy,fun u => LinearMap.congr_fun e.symm u⟩,?_⟩
  rintro F ⟨hf,s⟩
  exact congrArg Subtype.val (ai (show A ⟨F,hf⟩ = A D by rw [e]; exact LinearMap.ext (fun u => (s.act u).symm)))

end LieCharTwo.WeightRep
