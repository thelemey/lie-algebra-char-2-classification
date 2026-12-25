import LieCharTwo.Support
import LieCharTwo.RootForms

namespace LieCharTwo.Frame.Binary
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {a b c : Index n}

abbrev Form (n : ℕ) := LinearMap.BilinForm (ZMod 2) (Index n)

theorem add_self (a : Index n) : a+a = 0 := by
  ext i; exact (by decide : ∀ x : ZMod 2, x+x = 0) _

theorem twice (a b : Index n) : a+(a+b) = b := by rw [← add_assoc,add_self,zero_add]

theorem sum_ne (h : a ≠ b) : a+b ≠ 0 := fun e => h (by simpa [e] using (twice a b))

variable (T) (β : Form n)

/-- The nonzero weights span the binary index space by faithfulness of the torus. -/
theorem detects (f : Module.Dual (ZMod 2) (Index n)) (hf : f ≠ 0) :
    ∃ b : Index n, f b = 1 ∧ T.X b ≠ ⊥ := by
  let E := Pi.basisFun (ZMod 2) (Fin n)
  let r (i : Fin n) := scalar k (f (E i))
  let D := ∑ i, r i • T.op i
  have val {b : Index n} (x : L) (hx : x ∈ T.X b) : D x = scalar k (f b) • x := by
    have g := congrArg f (E.sum_repr b)
    simp only [map_sum,map_smul,E,Pi.basisFun_repr,smul_eq_mul] at g
    have eq : scalar k (f b) = ∑ i, scalar k (b i) * r i := by
      simpa only [map_sum,map_mul,r] using (congrArg (scalar k) g).symm
    let ev : LieDerivation k L L →ₗ[k] L := ⟨⟨fun t => t x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change ev (∑ i, r i • T.op i) = _
    rw [map_sum,eq,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change r i • T.op i x = _
    rw [hx i,smul_smul,mul_comm]
  by_contra! h
  have z : D = 0 := by
    ext x
    have hx : x ∈ ⨆ b, T.X b := by rw [T.span_weights]; trivial
    refine Submodule.iSup_induction T.X (motive := fun y => D y = 0) hx ?_ (map_zero D) ?_
    · intro i y hy
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f i) with e | e
      · rw [val y hy,e,map_zero,zero_smul]
      · rw [h i e,Submodule.mem_bot] at hy; rw [hy,map_zero]
    · intro x y g p; rw [map_add,g,p,zero_add]
  have all := Fintype.linearIndependent_iff.mp T.independent r z
  apply hf; apply E.ext
  intro i
  exact (scalar k).injective ((all i).trans (map_zero (scalar k)).symm)

abbrev Adj (a : Index n) := {i : Index n // β a i = 1}

def side (a : Index n) : Submodule k L := ⨆ i : Adj β a, T.X i.val

variable [LieAlgebra.IsSimple k L]

theorem side_top (nd : β.Nondegenerate) (ha : a ≠ 0) :
    side T β a ⊔ brackets (side T β a) = ⊤ := by
  obtain ⟨b,hb,nb⟩ := detects T (β a) (fun h => ha (nd.1 a fun i => DFunLike.congr_fun h i))
  apply odd_span_top
  · intro bot
    have sub : T.X b ≤ side T β a := le_iSup (fun i : Adj β a => T.X i.val) ⟨b,hb⟩
    exact nb (bot_unique (sub.trans bot.le))
  intro x w hw
  let S := side T β a ⊔ brackets (side T β a)
  have hx : x ∈ ⨆ i, T.X i := by rw [T.span_weights]; trivial
  refine Submodule.iSup_induction T.X (motive := fun y => ⁅y,w⁆ ∈ S) hx ?_ (by simp) ?_
  · intro i y hy
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (β a i) with e | e
    · refine Submodule.iSup_induction (fun j : Adj β a => T.X j.val)
        (motive := fun v => ⁅y,v⁆ ∈ S) hw ?_ (by simp) ?_
      · intro j v hv
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem
          (⟨i+j.val,by rw [map_add,e,j.2,zero_add]⟩ : Adj β a) (T.bracket_mem hy hv))
      · intro v u h g; rw [lie_add]; exact S.add_mem h g
    · exact Submodule.mem_sup_right (pair_mem (Submodule.mem_iSup_of_mem (⟨i,e⟩ : Adj β a) hy) hw)
  · intro v u h g; rw [add_lie]; exact S.add_mem h g

/-- Project the odd generation formula to any weight in the hyperplane. -/
theorem layers (nd : β.Nondegenerate) (ha : a ≠ 0) (hb : β a b = 0)
    (S : Submodule k L) (h : ∀ i j : Adj β a, i.val+j.val = b →
      ∀ x ∈ T.X i.val, ∀ y ∈ T.X j.val, ⁅x,y⁆ ∈ S) : T.X b ≤ S := by
  obtain ⟨P,fix,kill⟩ := T.selector b
  have hw (w : L) (m : w ∈ side T β a) : P w = 0 := by
    refine Submodule.iSup_induction (fun j : Adj β a => T.X j.val)
      (motive := fun v => P v = 0) m ?_ (map_zero P) ?_
    · intro i v hv
      exact kill i.val (fun e => zero_ne_one (hb.symm.trans (e ▸ i.2))) v hv
    · intro v u g t; rw [map_add,g,t,zero_add]
  intro x hx
  have m : x ∈ side T β a ⊔ brackets (side T β a) := by rw [side_top T β nd ha]; trivial
  obtain ⟨w,mw,v,mv,e⟩ := Submodule.mem_sup.mp m
  rw [← fix x hx,← e,map_add,hw w mw,zero_add]
  clear e m
  induction mv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,hp,q,hq,rfl⟩ := hz
    refine Submodule.iSup_induction (fun i : Adj β a => T.X i.val)
      (motive := fun r => P ⁅r,q⁆ ∈ S) hp ?_ (by simp) ?_
    · intro i r hr
      refine Submodule.iSup_induction (fun j : Adj β a => T.X j.val)
        (motive := fun s => P ⁅r,s⁆ ∈ S) hq ?_ (by simp) ?_
      · intro j s hs
        by_cases g : i.val+j.val = b
        · rw [fix _ (g ▸ T.bracket_mem hr hs)]; exact h i j g r hr s hs
        · rw [kill _ g _ (T.bracket_mem hr hs)]; exact S.zero_mem
      · intro u y g t; rw [lie_add,map_add]; exact S.add_mem g t
    · intro u y g t; rw [add_lie,map_add]; exact S.add_mem g t
  | zero => simp
  | add u y _ _ g t => rw [map_add]; exact S.add_mem g t
  | smul r u _ g => rw [map_smul]; exact S.smul_mem r g

theorem stable (nd : β.Nondegenerate) (ha : a ≠ 0) (I : Submodule k L)
    (ne : I ≠ ⊥) (st : ∀ b : Index n, b ≠ 0 → ∀ x ∈ T.X b, ∀ y ∈ I, ⁅x,y⁆ ∈ I) : I = ⊤ := by
  let W := side T β a
  have ht : W ⊔ brackets W = ⊤ := side_top T β nd ha
  have sw (w : L) (hw : w ∈ W) (x : L) (hx : x ∈ I) : ⁅w,x⁆ ∈ I := by
    refine Submodule.iSup_induction (fun i : Adj β a => T.X i.val)
      (motive := fun y => ⁅y,x⁆ ∈ I) hw ?_ (by simp) ?_
    · intro i y hy
      exact st i.val (fun e => by have h := i.2; rw [e,map_zero] at h; exact zero_ne_one h) y hy x hx
    · intro u v g t; rw [add_lie]; exact I.add_mem g t
  have ideal (x y : L) (hy : y ∈ I) : ⁅x,y⁆ ∈ I := by
    have hx : x ∈ W ⊔ brackets W := by rw [ht]; trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_lie]
    apply I.add_mem (sw _ hu _ hy)
    clear hx
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p,hp,q,hq,rfl⟩ := hz
      rw [twice_lie k]; exact I.add_mem (sw _ hp _ (sw _ hq _ hy)) (sw _ hq _ (sw _ hp _ hy))
    | zero => simp
    | add p q _ _ hp hq => rw [add_lie]; exact I.add_mem hp hq
    | smul r p _ hp => rw [smul_lie]; exact I.smul_mem r hp
  let J : LieIdeal k L := ⟨I,fun {x y} hy => ideal x y hy⟩
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top J with e | e
  · exact (ne (congrArg (fun J : LieIdeal k L => J.toSubmodule) e)).elim
  · exact congrArg (fun J : LieIdeal k L => J.toSubmodule) e

end LieCharTwo.Frame.Binary
