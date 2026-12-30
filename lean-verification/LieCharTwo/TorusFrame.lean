import LieCharTwo.TorusChart
import LieCharTwo.BasisJacobi
import LieCharTwo.Weights

namespace LieCharTwo.TorusFrame

open Module SparsePairs TorusChart
open PairMinor (F)

def label (a : A) : Index 3 := fun j => if bit a j then 1 else 0

theorem nz : ∀ a, label a ≠ 0 := by decide +kernel

theorem inj : ∀ a b, label a = label b → a = b := by decide +kernel

theorem labels : ∀ a : Index 3, a = 0 ∨ ∃ l, a = label l := by decide

def coord : J → A := ![0,1,3]

theorem axis : ∀ i j, bit (coord i) j = decide (i = j) := by decide +kernel

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

/-- The toral frame uses no regularity of pairings. -/
structure Action (b : Basis Idx k L) : Prop where
  co : ∀ i j, ⁅tor b i,tor b j⁆ = 0
  act : ∀ a i j, ⁅tor b j,root b a i⁆ = if bit a j then root b a i else 0

def ofChart (b : Basis Idx k L) (h : Chart b) : Action b := ⟨h.co,h.act⟩

variable (b : Basis Idx k L) (h : Action b)

omit [CharP k 2] in
include h in
theorem independent : LinearIndependent k (fun j => ad k L (tor b j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  simp only [← map_smul,← map_sum] at hc
  have g := DFunLike.congr_fun hc (root b (coord i) 0)
  rw [ad_apply,sum_lie,LieDerivation.zero_apply] at g
  simp [smul_lie,h.act,axis] at g
  exact g.resolve_right (b.ne_zero _)

noncomputable def frame (h : Action b) : Frame k L 3 where
  op i := ad k L (tor b i)
  inside i := ad_mem _
  independent := independent b h
  commute i j x := by simp only [ad_apply]; rw [leibniz_lie,h.co,zero_lie,zero_add]
  idem i x := by
    simp only [ad_apply]
    refine BasisJacobi.extend b (P := fun y => ⁅tor b i,⁅tor b i,y⁆⁆ = ⁅tor b i,y⁆) ?_ (by simp) ?_ ?_ x
    · rintro (j|⟨a,j⟩)
      · change ⁅_,⁅_,tor b j⁆⁆ = ⁅_,tor b j⁆
        rw [h.co,lie_zero]
      change ⁅_,⁅_,root b a j⁆⁆ = ⁅_,root b a j⁆
      rw [h.act]; split <;> simp_all [h.act]
    · intro u v hu hv; rw [lie_add,lie_add,hu,hv]
    · intro c v hv; rw [lie_smul,lie_smul,hv]

theorem tor_mem (i : J) : tor b i ∈ (frame b h).H := by
  intro j
  change ad k L (tor b j) (tor b i) = scalar k 0 • tor b i
  simp [h.co]

theorem root_mem (a : A) (i : F) : root b a i ∈ (frame b h).X (label a) := by
  intro j
  change ad k L (tor b j) (root b a i) = scalar k (label a j) • root b a i
  rw [ad_apply,h.act,label]; split <;> simp

theorem bound (a : Index 3) (S : Submodule k L)
    (t : a = 0 → ∀ i, tor b i ∈ S) (r : ∀ l, a = label l → ∀ i, root b l i ∈ S) :
    (frame b h).X a ≤ S := by
  obtain ⟨P,idP,kill⟩ := (frame b h).selector a
  intro x hx
  rw [← idP x hx]
  refine BasisJacobi.extend b (P := fun y => P y ∈ S) ?_ (by simp) ?_ ?_ x
  · rintro (j|⟨l,i⟩)
    · change P (tor b j) ∈ S
      by_cases eq : a = 0
      · subst a; rw [idP _ (tor_mem b h j)]; exact t rfl j
      rw [kill 0 (Ne.symm eq) _ (tor_mem b h j)]; exact S.zero_mem
    change P (root b l i) ∈ S
    by_cases eq : a = label l
    · subst a; rw [idP _ (root_mem b h l i)]; exact r l rfl i
    rw [kill _ (Ne.symm eq) _ (root_mem b h l i)]; exact S.zero_mem
  · intro u v hu hv; rw [map_add]; exact S.add_mem hu hv
  · intro c v hv; rw [map_smul]; exact S.smul_mem c hv

theorem H : (frame b h).H = Submodule.span k (Set.range (tor b)) := by
  refine le_antisymm (bound b h 0 _ (fun _ i => Submodule.subset_span (Set.mem_range_self i))
    (fun l eq => (nz l eq.symm).elim)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩; exact tor_mem b h i

theorem X (a : A) : (frame b h).X (label a) = space b a := by
  refine le_antisymm (bound b h _ _ (fun e => (nz a e).elim) ?_) (Submodule.span_le.mpr ?_)
  · intro l e i
    rw [inj l a e.symm]; exact Submodule.subset_span (Set.mem_range_self i)
  · rintro _ ⟨i,rfl⟩; exact root_mem b h a i

theorem dim : finrank k (frame b h).H = 3 := by
  rw [H,finrank_span_eq_card]
  · exact Fintype.card_fin 3
  · exact b.linearIndependent.comp Sum.inl Sum.inl_injective

theorem full : (frame b h).Full 8 := by
  refine ⟨by decide,fun a ha => ?_⟩
  obtain ⟨l,rfl⟩ := (labels a).resolve_left ha
  rw [Frame.mult,X,space,finrank_span_eq_card]
  · exact Fintype.card_fin 8
  · exact b.linearIndependent.comp (fun i : F => Sum.inr (l,i)) (by intro i j e; simpa using e)

include h in
theorem faithful : Function.Injective (ad k L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have t : x ∈ (frame b h).H := by
    intro j
    change ad k L (tor b j) x = scalar k 0 • x
    rw [ad_apply,← lie_skew,← ad_apply (k := k),hx]; simp
  rw [H] at t
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp t
  rw [← e,map_sum] at hx
  simp only [map_smul] at hx
  have g : c = 0 := funext (Fintype.linearIndependent_iff.mp (independent b h) c hx)
  rw [← e,g]; simp

end LieCharTwo.TorusFrame
