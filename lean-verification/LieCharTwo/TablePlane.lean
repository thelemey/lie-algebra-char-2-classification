import LieCharTwo.PlaneLie
import LieCharTwo.PlaneRecognition
import LieCharTwo.PlaneSquares

namespace LieCharTwo.TablePlane

open Module PlaneData PlaneBits

attribute [local instance] PlaneLie.ring PlaneLie.algebra

set_option maxHeartbeats 2000000

theorem cover_index : ∀ i : I, i = 0 ∨ i = 1 ∨ ∃ j u, i = axes j u := by decide +kernel

theorem act_index : ∀ j i u,
    br (Fin.castLE (by decide : 2 ≤ 26) i) (axes j u) =
      if ht j i then (axes j u).val else 26 := by decide +kernel

theorem dual_index : ∀ j i u, br (dual (axes j i)) (axes j u) =
    if axes j u = axes j i then axis j else 26 := by decide +kernel

variable (k : Type*) [Field k] [CharP k 2]

noncomputable def X (j : Fin 3) : Submodule k (I → k) :=
  Submodule.span k (Set.range fun i => e k (axes j i))

theorem mem (j i) : e k (axes j i) ∈ X k j := Submodule.subset_span ⟨i,rfl⟩

theorem nonzero (j : Fin 3) : ∃ x ∈ X k j, x ≠ 0 :=
  ⟨_,mem k j 0,(e k).ne_zero _⟩

theorem weight (j : Fin 3) (i : Fin 2) (x : I → k) (hx : x ∈ X k j) :
    ⁅e k (Fin.castLE (by decide : 2 ≤ 26) i),x⁆ = if ht j i then x else 0 := by
  unfold X at hx
  induction hx using Submodule.span_induction with
  | mem y m =>
    obtain ⟨u,rfl⟩ := m
    rw [PlaneLie.table,act_index]
    split
    · exact single k _
    exact zero k
  | zero => simp
  | add y w _ _ hy hw => rw [lie_add,hy,hw]; split <;> simp
  | smul a y _ hy => rw [lie_smul,hy]; split <;> simp

theorem pair (j : Fin 3) (i : Fin 8) (x : I → k) (hx : x ∈ X k j) :
    ⁅e k (dual (axes j i)),x⁆ = x (axes j i) • vec k (mask (axis j)) := by
  unfold X at hx
  induction hx using Submodule.span_induction with
  | mem y m =>
    obtain ⟨u,rfl⟩ := m
    rw [PlaneLie.table,dual_index]
    by_cases g : axes j u = axes j i
    · rw [if_pos g]; simp [e,g]
    rw [if_neg g,show mask 26 = 0 by rfl,zero]; simp [e,g,Ne.symm g]
  | zero => simp
  | add y w _ _ hy hw => rw [lie_add,hy,hw,Pi.add_apply,add_smul]
  | smul a y _ hy => rw [lie_smul,hy,Pi.smul_apply,smul_eq_mul,smul_smul]

theorem detect (j : Fin 3) (x : I → k) (hx : x ∈ X k j) (n : x ≠ 0) :
    ∃ w : I → k, ⁅w,x⁆ = vec k (mask (axis j)) := by
  obtain ⟨i,g⟩ : ∃ i, x (axes j i) ≠ 0 := by
    by_contra! h
    apply n
    funext l
    by_cases u : ∃ i, l = axes j i
    · obtain ⟨i,rfl⟩ := u; exact h i
    push Not at u
    suffices ∀ v ∈ X k j, v l = 0 from this x hx
    intro v hv
    unfold X at hv
    induction hv using Submodule.span_induction with
    | mem y m => obtain ⟨t,rfl⟩ := m; simp [e,u t,(u t).symm]
    | zero => rfl
    | add y w _ _ hy hw => simp [hy,hw]
    | smul a y _ hy => simp [hy]
  exact ⟨(x (axes j i))⁻¹ • e k (dual (axes j i)),by rw [smul_lie,pair k j i x hx,inv_smul_smul₀ g]⟩

theorem cover (x : I → k) :
    ∃ a b : k, ∃ u ∈ X k 0, ∃ v ∈ X k 1, ∃ w ∈ X k 2,
      x = a • e k 0 + b • e k 1 + u + v + w := by
  let S := (k ∙ e k 0) ⊔ (k ∙ e k 1) ⊔ X k 0 ⊔ X k 1 ⊔ X k 2
  have t : x ∈ S := by
    refine BasisJacobi.extend (e k) (P := fun y => y ∈ S) ?_ S.zero_mem
      (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c) x
    intro i
    unfold S
    rcases cover_index i with rfl|rfl|⟨j,l,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    fin_cases j
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (mem k 0 l)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (mem k 1 l))
    exact Submodule.mem_sup_right (mem k 2 l)
  obtain ⟨y,hy,w,hw,h⟩ := Submodule.mem_sup.mp t
  obtain ⟨z,hz,v,hv,g⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,hr,u,hu,f⟩ := Submodule.mem_sup.mp hz
  obtain ⟨l,hl,m,hm,p⟩ := Submodule.mem_sup.mp hr
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hl
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨a,b,u,hu,v,hv,w,hw,by rw [ha,hb,p,f,g,h]⟩

theorem squares (x : I → k) : ∃ v : I → k, ∀ w : I → k, ⁅x,⁅x,w⁆⁆ = ⁅v,w⁆ := by
  refine BasisJacobi.extend (e k) (P := fun y => ∃ v : I → k, ∀ w : I → k, ⁅y,⁅y,w⁆⁆ = ⁅v,w⁆)
    (fun i => ⟨_,PlaneLie.squares k i⟩) ⟨0,by simp⟩ ?_ ?_ x
  · rintro u v ⟨a,h⟩ ⟨b,g⟩
    exact ⟨a+b+⁅u,v⁆,fun w => by rw [PlaneSquares.polar (k := k),h,g,add_lie,add_lie]⟩
  rintro c u ⟨a,h⟩
  exact ⟨c^2 • a,fun w => by rw [smul_lie,smul_lie,smul_lie,lie_smul,h,smul_smul,pow_two]⟩

noncomputable def plane : PlaneModel.Plane k (I → k) where
  H := e k 0
  K := e k 1
  X := X k 0
  Y := X k 1
  Z := X k 2
  hx := fun x h => weight k 0 0 x h
  kx := fun x h => weight k 0 1 x h
  hy := fun x h => weight k 1 0 x h
  ky := fun x h => weight k 1 1 x h
  hz := fun x h => weight k 2 0 x h
  kz := fun x h => weight k 2 1 x h
  hk := (PlaneLie.table k 0 1).trans (zero k)
  nx := nonzero k 0
  ny := nonzero k 1
  nz := nonzero k 2
  dx := fun x m n => by
    obtain ⟨w,h⟩ := detect k 0 x m n
    exact ⟨w,h.trans (single k 0)⟩
  dy := fun x m n => by
    obtain ⟨w,h⟩ := detect k 1 x m n
    exact ⟨w,h.trans (single k 1)⟩
  dz := fun x m n => by
    obtain ⟨w,h⟩ := detect k 2 x m n
    exact ⟨w,h.trans (double k)⟩
  cover := cover k
  squares := squares k

theorem identify [IsAlgClosed k] : Nonempty ((I → k) ≃ₗ⁅k⁆ Sp8.Q k) :=
  PlaneRecognition.large (plane k) (by rw [Module.finrank_pi] <;> rfl)

end LieCharTwo.TablePlane
