import LieCharTwo.BinaryLines

namespace LieCharTwo.Frame.Binary
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {a b c : Index n}

structure Data (T : Frame k L n) (β : Form n) where
  nd : β.Nondegenerate
  ba : β.IsAlt
  proj : Projects T β
  act : Active T
  r : Index n → L →ₗ[k] k
  line : ∀ a, a ≠ 0 → T.X a ≠ ⊥ → ∃ v ∈ T.X a, v ≠ 0 ∧ ∀ t ∈ T.H, ⁅t,v⁆ = r a t • v
  strict : ∀ a, a ≠ 0 → T.X a ≠ ⊥ → StrictFamily (adjust T a (r a))
  j : Index n → Index n
  adj : ∀ a, a ≠ 0 → β a (j a) = 1 ∧ T.X (j a) ≠ ⊥
  P : Index n → L →ₗ[k] L
  fix : ∀ a, ∀ x ∈ T.X a, P a x = x
  kill : ∀ a b, b ≠ a → ∀ x ∈ T.X b, P a x = 0

variable {β : Form n}

theorem make [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L]
    (rank : HasRank k L n) (nd : β.Nondegenerate) (ba : β.IsAlt) (p : Projects T β)
    (act : Active T) : Nonempty (Data T β) := by
  classical
  choose P fix kill using T.selector
  choose j adj using fun a (ha : a ≠ 0) => detects T (β a) (fun h => ha (nd.1 a fun i => DFunLike.congr_fun h i))
  choose r h using fun a ha ne => root_line nd ba p (a := a) ha ne
  let R (a : Index n) := if g : a ≠ 0 ∧ T.X a ≠ ⊥ then r a g.1 g.2 else 0
  let f (a : Index n) := if ha : a ≠ 0 then j a ha else 0
  refine ⟨⟨nd,ba,p,act,R,?_,?_,f,?_,P,fix,kill⟩⟩
  · intro a ha ne; simpa only [R,dite_eq_left (And.intro ha ne)] using h a ha ne
  · intro a ha ne
    obtain ⟨v,hv,nv,g⟩ := h a ha ne
    rw [show R a = r a ha ne by simp [R,ha,ne]]
    exact strict_of_line rank ha _ hv nv g
  · intro a ha; simpa [f,ha] using adj a ha

namespace Data
variable (C : Data T β)

def component (i : Index n) : LinearMap.BilinForm k L :=
  LinearMap.mk₂ k (fun x y => C.r (C.j i) ⁅C.P i x,C.P i y⁆)
    (by intros; simp only [map_add,add_lie]) (by intros; simp only [map_smul,smul_lie])
    (by intros; simp only [map_add,lie_add]) (by intros; simp only [map_smul,lie_smul])

def B : LinearMap.BilinForm k L := ∑ i, C.component i

theorem B_eq {x y : L} (hx : x ∈ T.X a) (hy : y ∈ T.X a) : C.B x y = C.r (C.j a) ⁅x,y⁆ := by
  unfold B
  rw [LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_eq_single a]
  · change C.r (C.j a) ⁅C.P a x,C.P a y⁆ = _
    rw [C.fix a x hx,C.fix a y hy]
  · intro i _ ne
    change C.r (C.j i) ⁅C.P i x,C.P i y⁆ = 0
    rw [C.kill i a ne.symm x hx,zero_lie,map_zero]
  · simp

theorem sym (x y : L) : C.B x y = C.B y x := by
  unfold B
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change C.r (C.j i) ⁅C.P i x,C.P i y⁆ = C.r (C.j i) ⁅C.P i y,C.P i x⁆
  rw [swap_lie k]

theorem alt (a : Index n) : (C.B.restrict (T.X a)).IsAlt := by
  intro x
  change C.B x x = 0
  rw [C.B_eq x.2 x.2,lie_self,map_zero]

theorem eval (ha : a ≠ 0) (hb : b ≠ 0) (ne : T.X b ≠ ⊥) {x y : L}
    (hx : x ∈ T.X a) (hy : y ∈ T.X a) : C.r b ⁅x,y⁆ = C.B x y * scalar k (β a b) := by
  obtain ⟨r,h⟩ := C.proj a ha _ (pair_mem hx hy)
  have g (i : Index n) (hi : i ≠ 0) (ni : T.X i ≠ ⊥) :
      C.r i ⁅x,y⁆ = r * scalar k (β a i) := by
    obtain ⟨v,hv,nv,e⟩ := C.line i hi ni
    exact h i v hv nv _ (e _ (T.same_mem_H hx hy))
  obtain ⟨adj,nj⟩ := C.adj a ha
  rw [g b hb ne,C.B_eq hx hy,g _ (adj_ne adj).2 nj,adj,map_one,mul_one]

theorem derived (ha : a ≠ 0) (ne : T.X a ≠ ⊥) (t : L) (ht : t ∈ T.H) (u : L) (hu : u ∈ T.H) :
    C.r a ⁅t,u⁆ = 0 := by
  obtain ⟨v,_,hn,h⟩ := C.line a ha ne
  apply (smul_eq_zero.mp (show C.r a ⁅t,u⁆ • v = 0 from ?_)).resolve_right hn
  rw [← h _ (T.same_mem_H (a := 0) ht hu),twice_lie k,h u hu,h t ht,lie_smul,lie_smul,
    h u hu,h t ht,smul_comm,double_zero k]

theorem invH (ha : a ≠ 0) (t) (ht : t ∈ T.H) (x) (hx : x ∈ T.X a) (y) (hy : y ∈ T.X a) :
    C.B ⁅t,x⁆ y = C.B x ⁅t,y⁆ := by
  obtain ⟨adj,nj⟩ := C.adj a ha
  have act (z) (hz : z ∈ T.X a) : ⁅t,z⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) ht hz
  rw [C.B_eq (act x hx) hy,C.B_eq hx (act y hy),twice_lie k,map_add,
    C.derived (adj_ne adj).2 nj _ ht _ (T.same_mem_H hx hy),zero_add]

include C in
theorem separate (_ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) {r s : k}
    (h : ∀ i, i ≠ 0 → T.X i ≠ ⊥ → r * scalar k (β a i) = s * scalar k (β b i)) : s = 0 := by
  obtain ⟨ib,nb⟩ := C.adj b hb
  have v := h _ (adj_ne ib).2 nb
  rw [ib,map_one,mul_one] at v
  by_contra ns
  have e : r = s := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (β a (C.j b)) with z | z
    · rw [z,map_zero,mul_zero] at v; exact (ns v.symm).elim
    · simpa [z] using v
  subst r
  obtain ⟨i,hi,ni⟩ := detects T (β (a+b)) (fun h => sum_ne ab
    (C.nd.1 _ fun j => DFunLike.congr_fun h j))
  have he := (scalar k).injective (mul_left_cancel₀ ns (h i (adj_ne hi).2 ni))
  rw [map_add,LinearMap.add_apply,he,show ∀ x : ZMod 2, x+x = 0 by decide] at hi
  exact zero_ne_one hi

theorem inv (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (x) (hx : x ∈ T.X a)
    (v) (hv : v ∈ T.X b) (w) (hw : w ∈ T.X (a+b)) : C.B ⁅x,v⁆ w = C.B v ⁅x,w⁆ := by
  have hw' : ⁅x,w⁆ ∈ T.X b := twice a b ▸ T.bracket_mem hx hw
  have hv' : ⁅v,w⁆ ∈ T.X a := by
    have g := T.bracket_mem hv hw
    rwa [add_comm a b,twice] at g
  apply sub_eq_zero.mp
  apply C.separate (r := C.B x ⁅v,w⁆ - C.B ⁅x,v⁆ w) ha hb hab
  intro i hi ni
  have g := congrArg (C.r i) (twice_lie k x v w)
  rw [map_add,C.eval (sum_ne hab) hi ni (T.bracket_mem hx hv) hw,
    C.eval ha hi ni hx hv',C.eval hb hi ni hv hw',map_add,LinearMap.add_apply,map_add] at g
  linear_combination -g

theorem decompose (x : L) : (∑ i, C.P i x) = x := by
  have hx : x ∈ ⨆ b, T.X b := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun v => (∑ i, C.P i v) = v) hx ?_ (by simp) ?_
  · intro i v hv
    rw [Finset.sum_eq_single i,C.fix i v hv]
    · exact fun j _ h => C.kill j i h.symm _ hv
    · simp
  · intro y z h g; simp only [map_add,Finset.sum_add_distrib,h,g]

theorem proj_eigen (t : T.H) {x : L} {s : k} (h : ⁅t.val,x⁆ = s • x) (i : Index n) :
    C.P i x ∈ T.X i ∧ ⁅t.val,C.P i x⁆ = s • C.P i x := by
  have hx : x ∈ ⨆ b, T.X b := by rw [T.span_weights]; trivial
  suffices C.P i x ∈ T.X i ∧ ⁅t.val,C.P i x⁆ = C.P i ⁅t.val,x⁆ by rwa [h,map_smul] at this
  clear h
  refine Submodule.iSup_induction T.X
    (motive := fun v => C.P i v ∈ T.X i ∧ ⁅t.val,C.P i v⁆ = C.P i ⁅t.val,v⁆) hx ?_ (by simp) ?_
  · intro j v hv
    have g : ⁅t.val,v⁆ ∈ T.X j := by simpa using T.bracket_mem (a := 0) t.2 hv
    by_cases e : j = i
    · subst j; rw [C.fix i v hv,C.fix i _ g]; exact ⟨hv,rfl⟩
    · rw [C.kill i j e v hv,C.kill i j e _ g]; simp
  · rintro u v ⟨hu,e⟩ ⟨hv,g⟩; rw [map_add,lie_add,e,g,lie_add,map_add]
    exact ⟨Submodule.add_mem _ hu hv,rfl⟩

theorem nonzero [FiniteDimensional k L] [IsAlgClosed k] :
    ∃ a : Index n, a ≠ 0 ∧ ∃ x ∈ T.X a, ∃ y ∈ T.X a, C.B x y ≠ 0 := by
  obtain ⟨a,ha,t,ht,nt⟩ := C.act
  obtain ⟨r,h⟩ := C.proj a ha t ht
  obtain ⟨adj,nj⟩ := C.adj a ha
  obtain ⟨v,hv,nv,g⟩ := C.line _ (adj_ne adj).2 nj
  have h0 := (normal a).1 ht
  have e := h _ v hv nv _ (g t h0)
  rw [adj,map_one,mul_one] at e
  by_contra! no
  have z : J T a ≤ LinearMap.ker (C.r (C.j a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change C.r (C.j a) ⁅x,y⁆ = 0
    rw [← C.B_eq hx hy]; exact no a ha x hx y hy
  have zr : r = 0 := e.symm.trans (z ht)
  apply nt; apply nil_of_spectrum
  intro x nx s hs
  have ex : ∃ i, C.P i x ≠ 0 := by
    by_contra! all
    apply nx; rw [← C.decompose x]; simp [all]
  obtain ⟨i,ni⟩ := ex
  have ex' : ⁅t,x⁆ = s • x := by rw [← ad_apply (k := k)]; exact hs
  obtain ⟨hi,ei⟩ := C.proj_eigen ⟨t,h0⟩ ex' i
  rw [h i _ hi ni s ei,zr,zero_mul]

end Data
end LieCharTwo.Frame.Binary
