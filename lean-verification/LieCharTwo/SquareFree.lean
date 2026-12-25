import Mathlib

namespace LieCharTwo.SquareFree
open Module LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m r : ℕ}

abbrev Mono (m r : ℕ) := Fin r × (Fin m → Bool)

def split (m r : ℕ) : Mono (m+1) r ≃ Mono m r ⊕ Mono m r where
  toFun p := if p.2 0 then .inl (p.1,Fin.tail p.2) else .inr (p.1,Fin.tail p.2)
  invFun := Sum.elim (fun p => (p.1,Fin.cons true p.2)) (fun p => (p.1,Fin.cons false p.2))
  left_inv := by
    rintro ⟨i,s⟩
    cases h : s 0 <;> simp [h] <;> rw [← h,Fin.cons_self_tail]
  right_inv := by
    rintro (⟨i,s⟩ | ⟨i,s⟩) <;> simp

/-- Copies of the regular module of the truncated polynomial algebra. The bit
vector is the exponent vector. Repeated multiplication by a variable gives zero. -/
def Free (P : Fin m → End k V) : Prop :=
  ∃ (r : ℕ) (b : Module.Basis (Mono m r) k V), ∀ i j s,
    P i (b (j,s)) = if s i then 0 else b (j,Function.update s i true)

theorem pair (D Q : End k V) (sq : ∀ x, D (D x) = 0) (h : ∀ x, D (Q x) = Q (D x) + x) :
    ∃ e : (ker D × ker D) ≃ₗ[k] V, ∀ x y, e (x,y) = x.val + Q y := by
  let K := ker D
  let f := K.subtype.coprod (Q.comp K.subtype)
  have sec (x : K) : D (Q x) = x := by rw [h,show D x = 0 from x.2,map_zero,zero_add]
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ hxy
      change x.val + Q y = 0 at hxy
      have g := congrArg D hxy
      rw [map_add,sec,show D x = 0 from x.2,zero_add,map_zero] at g
      have z : y = 0 := Subtype.ext g
      subst y; exact Prod.ext (Subtype.ext (by simpa using hxy)) rfl
    · intro x
      let y : K := ⟨D x,sq x⟩
      refine ⟨(⟨x - Q y,?_⟩,y),sub_add_cancel _ _⟩
      change D (x - Q y) = 0; rw [map_sub,sec]; exact sub_self _
  exact ⟨LinearEquiv.ofBijective f bij,fun _ _ => rfl⟩

theorem free [FiniteDimensional k V] (P Q : Fin m → End k V)
    (sq : ∀ i x, P i (P i x) = 0) (pp : ∀ i j x, P i (P j x) = P j (P i x))
    (pq : ∀ i j x, P i (Q j x) = Q j (P i x) + if i = j then x else 0) : Free P := by
  induction m generalizing V with
  | zero =>
    let e := (Equiv.prodUnique (Fin (finrank k V)) (Fin 0 → Bool)).symm
    exact ⟨_,(Module.finBasis k V).reindex e,fun i => Fin.elim0 i⟩
  | succ m ih =>
    let K := ker (P 0)
    let p : Fin m → End k K := fun i => (P i.succ).restrict (by
      intro x hx
      change P 0 (P i.succ x) = 0
      rw [pp,show P 0 x = 0 from hx,map_zero])
    let q : Fin m → End k K := fun i => (Q i.succ).restrict (by
      intro x hx
      change P 0 (Q i.succ x) = 0
      rw [pq,show P 0 x = 0 from hx,map_zero,zero_add,ite_eq_right (Fin.succ_ne_zero i).symm])
    have hp (i j : Fin m) (x : K) : p i (q j x) = q j (p i x) + if i = j then x else 0 := by
      apply Subtype.ext
      change P i.succ (Q j.succ x) = Q j.succ (P i.succ x) + _
      simp only [pq,Fin.succ_inj]; split <;> rfl
    obtain ⟨r,b,hb⟩ := ih p q (fun i x => Subtype.ext (sq i.succ x))
      (fun i j x => Subtype.ext (pp i.succ j.succ x)) hp
    obtain ⟨e,he⟩ := pair (P 0) (Q 0) (sq 0) (fun x => by simpa using pq 0 0 x)
    let B := ((b.prod b).map e).reindex (split m r).symm
    have ev (j : Fin r) (s : Fin (m+1) → Bool) : B (j,s) =
        if s 0 then (b (j,Fin.tail s)).val else Q 0 (b (j,Fin.tail s)) := by
      simp only [B,Module.Basis.reindex_apply,Module.Basis.map_apply,Equiv.symm_symm,
        Module.Basis.prod_apply,split,Equiv.coe_fn_mk]
      split <;> simp [he]
    refine ⟨r,B,?_⟩
    intro i j s
    cases i using Fin.cases with
    | zero =>
      have g : Fin.tail (Function.update s 0 true) = Fin.tail s := by funext l; simp [Fin.tail]
      rw [ev,ev,g,Function.update_self]
      split
      · exact (b (j,Fin.tail s)).2
      · rw [pq,show P 0 (b (j,Fin.tail s)) = 0 from (b _).2]; simp
    | succ i =>
      have g : Fin.tail (Function.update s i.succ true) = Function.update (Fin.tail s) i true := by
        funext l; simp [Fin.tail,Function.update_apply]
      have t := congrArg Subtype.val (hb i j (Fin.tail s))
      change P i.succ (b (j,Fin.tail s)) = _ at t
      rw [ev,ev,g,Function.update_of_ne (Fin.succ_ne_zero i).symm]
      cases hs : s i.succ <;> cases ht : s 0 <;>
        simp [Fin.tail,hs] at t ⊢ <;> simp [pq,t]

theorem common {ι : Type*} (P : ι → End k V) (D : End k V) (sq : ∀ i x, P i (P i x) = 0)
    (pp : ∀ i j x, P i (P j x) = P j (P i x)) (dp : ∀ i x, D (P i x) = P i (D x))
    (h : ∃ v, v ≠ 0 ∧ D v = 0) (s : Finset ι) : ∃ v, v ≠ 0 ∧ D v = 0 ∧ ∀ i ∈ s, P i v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨v,a,b⟩ := h; exact ⟨v,a,b,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v,a,b,g⟩ := ih
    by_cases t : P i v = 0
    · exact ⟨v,a,b,by simpa using And.intro t g⟩
    refine ⟨P i v,t,by rw [dp,b,map_zero],?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | m
    · exact sq _ _
    · rw [pp,g _ m,map_zero]

end LieCharTwo.SquareFree
