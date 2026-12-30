import LieCharTwo.EvenPlane
import LieCharTwo.SpecialVector

namespace LieCharTwo.PlaneCharacter

open Module LinearMap FanoDirections FullEight DualAxes PlaneParity PlaneSquares

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {a : I}

noncomputable def act : alg z →ₗ[k] End k (minus z) :=
  LinearMap.mk₂ k (fun (x : alg z) (w : minus z) => (⟨⁅(x : L),(w : L)⁆,mixed z x.property w.property⟩ : minus z))
    (by intros; apply Subtype.ext; simp [add_lie])
    (by intros; apply Subtype.ext; simp [smul_lie])
    (by intros; apply Subtype.ext; simp [lie_add])
    (by intros; apply Subtype.ext; simp [lie_smul])

theorem representation (x y : alg z) :
    act z ⁅x,y⁆ = act z x * act z y - act z y * act z x := by
  apply LinearMap.ext
  intro w
  exact Subtype.ext (lie_lie (x : L) (y : L) (w : L))

theorem scale {x v : L} {d : k} (h : Acts z x v d) (c : k) :
    Acts z (c • x) (c^2 • v) (c^2*d) := by
  constructor
  · intro w hw; rw [smul_lie,smul_lie,smul_lie,lie_smul,h.1 _ hw,smul_smul,pow_two]
  intro w hw; rw [smul_lie,smul_lie,smul_lie,lie_smul,h.2 _ hw,smul_smul,smul_add,smul_smul,pow_two]

variable [FiniteDimensional k L]

theorem external (h : ¬ inside z a) : a ≠ 0 ∧ p.χ a z.h ≠ 0 ∧ p.χ a z.h ≠ 1 := by
  have n : a ≠ 0 := fun u => h (Or.inl u)
  have f : z.i ≠ a := fun u => h (Or.inr (Or.inl u.symm))
  have g : a+z.j ≠ 0 := fun u => h (Or.inr (Or.inr (Or.inl (add_right_cancel
    (u.trans (PencilSwitch.cancel _).symm)))))
  have e : z.i ≠ a+z.j := by
    intro t; apply h
    exact Or.inr (Or.inr (Or.inr (by rw [t,add_assoc,PencilSwitch.cancel,add_zero])))
  have u := DualAxes.cross z (a := z.i) (b := a) ⟨z.pair.1,n,f⟩
  have t := DualAxes.cross z (a := z.i) (b := a+z.j) ⟨z.pair.1,g,e⟩
  rw [DualAxes.first] at u t
  refine ⟨n,u,fun r => t ?_⟩
  rw [p.add _ z.hm,r,z.jh,PencilElimination.twice (k := k)]

theorem vector : ∃ w ∈ minus z, w ≠ 0 := by
  obtain ⟨a,n⟩ := outside z
  obtain ⟨w,m,e⟩ := FullEight.nonzero p (external z n).1
  exact ⟨w,part (T := T) (A := fun i => ¬inside z i) n m,e⟩

theorem unique {x : L} {v r : alg z} (e : ∀ w ∈ plus z, ⁅x,⁅x,w⁆⁆ = ⁅(v : L),w⁆)
    (f : ∀ w ∈ plus z, ⁅x,⁅x,w⁆⁆ = ⁅(r : L),w⁆) : v = r := by
  letI := EvenPlane.simple z
  apply simple_ad_injective (k := k)
  apply LieDerivation.ext
  intro w
  rw [ad_apply,ad_apply]
  exact Subtype.ext ((e w w.property).symm.trans (f w w.property))

theorem scalar {x : L} {v r : alg z} {c d : k} (e : Acts z x v c) (f : Acts z x r d) : c = d := by
  obtain rfl := unique z (v := v) (r := r) e.1 f.1
  obtain ⟨w,m,n⟩ := vector z
  have t := add_left_cancel ((e.2 w m).symm.trans (f.2 w m))
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (c-d) • w = 0 by rw [sub_smul,t,sub_self])).resolve_right n)

theorem nonzero {v : alg z} {d : k} (h : Acts z z.h v d) : d ≠ 0 := by
  have e : v = EvenPlane.H z := by
    apply unique z (x := z.h) h.1
    intro w m
    exact congrArg Subtype.val (PlaneModel.idem (EvenPlane.plane z) ⟨w,m⟩).1
  subst v
  obtain ⟨a,n⟩ := outside z
  obtain ⟨ha,u,g⟩ := external z n
  obtain ⟨w,m,b⟩ := FullEight.nonzero p ha
  have f : ⁅z.h,⁅z.h,w⁆⁆ = ⁅z.h,w⁆ + d • w :=
    h.2 w (part (T := T) (A := fun i => ¬inside z i) n m)
  intro r
  rw [r,zero_smul,add_zero,p.act _ z.hm a _ m,lie_smul,p.act _ z.hm a _ m,smul_smul] at f
  apply g
  apply mul_left_cancel₀ u
  rw [mul_one]
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (p.χ a z.h * p.χ a z.h - p.χ a z.h) • w = 0 by
    rw [sub_smul,f,sub_self])).resolve_right b)

theorem character [IsAlgClosed k] :
    ∃ χ : alg z →ₗ[k] k, χ (EvenPlane.H z) ≠ 0 ∧
      ∀ x v : alg z, (∀ y : alg z, ⁅x,⁅x,y⁆⁆ = ⁅v,y⁆) →
        act z x ^ 2 = act z v + χ x ^ 2 • (1 : End k (minus z)) := by
  have t (x : alg z) : ∃ v : alg z, ∃ d, Acts z x v d := by
    obtain ⟨v,m,d,h⟩ := PlaneSquares.all z (x := x) x.property
    exact ⟨⟨v,m⟩,d,h⟩
  choose v d h using t
  have a (x y : alg z) : d (x+y) = d x + d y :=
    scalar z (v := v (x+y)) (r := v x+v y+⁅x,y⁆) (h _) (PlaneSquares.add z (h x) (h y))
  have b (c : k) (x : alg z) : d (c • x) = c^2 * d x :=
    scalar z (v := v (c • x)) (r := c^2 • v x) (h _) (scale z (h x) c)
  obtain ⟨χ,e⟩ := SpecialVector.root d a b
  refine ⟨χ,?_,?_⟩
  · intro r
    apply nonzero z (v := v (EvenPlane.H z)) (h (EvenPlane.H z))
    rw [← e,r,zero_pow (by decide : 2 ≠ 0)]
  intro x u hu
  have g : v x = u := unique z (x := x) (h x).1
    (fun w m => congrArg Subtype.val (hu ⟨w,m⟩))
  rw [← g,e,pow_two]
  apply LinearMap.ext
  intro w
  exact Subtype.ext ((h x).2 w w.property)

end LieCharTwo.PlaneCharacter
