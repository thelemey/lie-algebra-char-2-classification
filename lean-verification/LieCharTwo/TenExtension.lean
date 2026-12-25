import LieCharTwo.TenTriples

namespace LieCharTwo.TenTriples
open Module LinearMap
variable {k : Type*} [Field k] [CharP k 2]

variable {G : Type*} [AddCommGroup G]

abbrev J := Fin 4 × Fin 5
abbrev Bits := J → ZMod 2
abbrev unit (i : J) : Bits := Pi.single i 1

def Good (A : G →+ k) : Prop := ∀ x, x ≠ 0 → A x ≠ 0 ∧ A x ≠ 1

theorem bit_add (a b : ZMod 2) (t : k) :
    (if a+b = 0 then 0 else t) = (if a = 0 then 0 else t) + if b = 0 then 0 else t := by
  have H (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases H a with rfl|rfl <;> rcases H b with rfl|rfl <;>
    simp [show (1:ZMod 2)+1 = 0 by decide,CharTwo.add_self_eq_zero]

/-- The extra twenty independent binary directions. -/
theorem extend_labels [Finite G] [Infinite k] (A : G →+ k) (h : Good A) :
    ∃ B : G × Bits →+ k, Good B ∧ ∀ x, B (x,0) = A x := by
  classical
  have step (S : Finset J) : ∃ B : G × Bits →+ k, (∀ x, B (x,0) = A x) ∧
      ∀ x : G × Bits, (∀ j ∉ S, x.2 j = 0) → x ≠ 0 → B x ≠ 0 ∧ B x ≠ 1 := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨A.comp (AddMonoidHom.fst _ _),fun _ => rfl,?_⟩
      rintro ⟨x,y⟩ hy ne
      have z : y = 0 := funext fun j => hy j (by simp)
      exact h x fun e => ne (Prod.ext e z)
    | @insert i S hi ih =>
      obtain ⟨B,hB,g⟩ := ih
      obtain ⟨t,ht⟩ := ((Set.finite_range (fun x => -B x)).union
        (Set.finite_range (fun x => 1 - B x))).exists_notMem
      let F : G × Bits →+ k := {
        toFun := fun x => if x.2 i = 0 then 0 else t
        map_zero' := by simp
        map_add' := by
          intro x y
          exact bit_add (x.2 i) (y.2 i) t }
      refine ⟨B + F,fun x => by simp [F,hB],?_⟩
      intro x hx ne
      by_cases z : x.2 i = 0
      · have d : ∀ j ∉ S, x.2 j = 0 := by
          intro j hj; by_cases q : j = i
          · exact q.symm ▸ z
          exact hx _ (by simp [q,hj])
        simpa [F,z] using g x d ne
      simp only [AddMonoidHom.add_apply,show F x = t from by simp [F,z]]
      constructor
      · intro e; exact ht (.inl ⟨x,(eq_neg_of_add_eq_zero_right e).symm⟩)
      · intro e; exact ht (.inr ⟨x,(eq_sub_of_add_eq' e).symm⟩)
  obtain ⟨B,hB,g⟩ := step Finset.univ
  exact ⟨B,fun x => g x (by simp),hB⟩

variable {l : k} {u v w y r s : Fin 5 → k}

omit [CharP k 2] in
theorem pivot (hl : l ≠ 0) (x y : V k) (i j : Fin 6)
    (hi : a l i = 0) (hj : a l j = 0) (xi : x i = 1) (yi : y i = 0) (yj : y j = 1) :
    LinearIndependent k ![a l,x,y] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h z
  simp [Fin.sum_univ_succ] at h
  have h1 : g 1 = 0 := by simpa [hi,xi,yi] using congrFun h i
  have h2 : g 2 = 0 := by simpa [hj,h1,yj] using congrFun h j
  have h0 : g 0 = 0 := by simpa [a,h1,h2,hl] using congrFun h 0
  fin_cases z <;> assumption

theorem triples (hl : l ≠ 0) (hp : P l y r 0 ≠ P l y r 4) (u v w s : Fin 5 → k) :
    first l u v std = 0 ∧ second l w y s r std = 0 ∧
    ∀ i, LinearIndependent k ![a l,b u i,c v i] ∧
      LinearIndependent k ![a l,e w (P l y r) i,f y i] ∧ form std (a l) (e w (P l y r) i) ≠ 0 := by
  obtain ⟨h,g⟩ := (kernel_iff (u:=u) (v:=v) (w:=w) (s:=s) hl hp).mpr ⟨1,one_smul _ _ |>.symm⟩
  refine ⟨h,g,fun i => ⟨?_,?_,?_⟩⟩
  · apply pivot hl _ _ (![2,2,3,3,2] i) (![4,5,4,5,3] i) <;> fin_cases i <;> rfl
  · apply pivot hl _ _ 1 (![2,3,4,5,2] i) <;> fin_cases i <;> rfl
  · rw [standard]; fin_cases i <;> simp [a,e,hl]

omit [CharP k 2] in
theorem total (hl : l ≠ 0) {p : Fin 5 → k} {S : Submodule k (V k)}
    (ha : a l ∈ S) (hb : ∀ i, b u i ∈ S) (hc : ∀ i, c v i ∈ S) (he : e w p 0 ∈ S) :
    S = ⊤ := by
  have h0 : E 0 ∈ S := by
    convert S.smul_mem l⁻¹ ha using 1
    funext j; fin_cases j <;> simp [E,a,hl]
  have h2 : E 2 ∈ S := by
    convert S.sub_mem (hb 0) (S.smul_mem (u 0) h0) using 1
    funext j; fin_cases j <;> simp [E,b]
  have h3 : E 3 ∈ S := by
    convert S.sub_mem (hb 2) (S.smul_mem (u 2) h0) using 1
    funext j; fin_cases j <;> simp [E,b]
  have h4 : E 4 ∈ S := by
    convert S.sub_mem (hc 0) (S.smul_mem (v 0) h0) using 1
    funext j; fin_cases j <;> simp [E,c]
  have h5 : E 5 ∈ S := by
    convert S.sub_mem (hc 1) (S.smul_mem (v 1) h0) using 1
    funext j; fin_cases j <;> simp [E,c]
  have h1 : E 1 ∈ S := by
    convert S.sub_mem (S.sub_mem he (S.smul_mem (w 0) h0)) (S.smul_mem (p 0) h3) using 1
    funext j; simp only [Pi.sub_apply,Pi.smul_apply]; fin_cases j <;> simp [E,e]
  apply top_unique
  rw [← (Pi.basisFun k (Fin 6)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]; fin_cases i <;> assumption

variable [PerfectRing k 2]

noncomputable def lam : k →+ k :=
  (frobeniusEquiv k 2).symm.toAddMonoidHom.comp
    ((frobenius k 2).toAddMonoidHom + AddMonoidHom.id k)

theorem lam_sq (x : k) : (lam x)^2 = x^2+x :=
  (frobeniusEquiv k 2).apply_symm_apply ((frobenius k 2) x + x)

theorem exceptional {d x : k} (hd : d ≠ 0) (h : lam x + lam d * (x/d) = 0) :
    x = 0 ∨ x = d := by
  have g := eq_neg_of_add_eq_zero_left h
  rw [CharTwo.neg_eq,← mul_div_assoc,eq_div_iff hd] at g
  have t := congrArg (· ^ 2) g
  simp only [mul_pow,lam_sq] at t
  have z : d * (x * (x-d)) = 0 := by linear_combination -t
  simpa [hd,sub_eq_zero] using z

theorem separate (B : G × Bits →+ k) (h : Good B) {g : G} (hg : g ≠ 0) :
    let d := B (g,0)
    let Y := fun i => B (0,unit (3,i))
    lam d ≠ 0 ∧ P (lam d) (lam ∘ Y) (fun i => Y i / d) 0 ≠
      P (lam d) (lam ∘ Y) (fun i => Y i / d) 4 := by
  intro d Y
  obtain ⟨hd,h1⟩ := h (g,0) (by simp [hg])
  constructor
  · intro z
    have t := lam_sq d
    rw [z,zero_pow (by decide),sq,← mul_add_one] at t
    have e := (mul_eq_zero.mp t.symm).resolve_left hd
    exact h1 (by simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left e)
  intro bad
  have t : lam (Y 0 + Y 4) + lam d * ((Y 0 + Y 4)/d) = 0 := by
    rw [map_add,add_div,mul_add,add_add_add_comm]
    exact (congrArg (· + P (lam d) (lam ∘ Y) (fun i => Y i / d) 4) bad).trans
      (CharTwo.add_self_eq_zero _)
  let z : G × Bits := (0,unit (3,0)) + (0,unit (3,4))
  have ez : Y 0 + Y 4 = B z := (map_add B _ _).symm
  rcases exceptional hd t with e|e
  · exact (h z (fun E => by simpa [z,unit,Pi.single_apply] using congrArg (fun x : G × Bits => x.2 (3,0)) E)).1 (ez.symm.trans e)
  · apply (h (z-(g,0)) (by simp [z,hg])).1
    rw [map_sub,← ez,e,sub_self]

noncomputable def extendX (B : G × Bits →+ k) (X : G →+ V k) (D : J → V k) :
    G × Bits →+ V k where
  toFun x i := if i = 0 then lam (B x) else X x.1 i + ∑ j, if x.2 j = 0 then 0 else D j i
  map_zero' := by ext i; simp
  map_add' x y := by
    funext i
    by_cases q : i = 0
    · simp [q]
    simp only [q,ite_false,Pi.add_apply,Prod.fst_add,Prod.snd_add,map_add]
    simp only [bit_add,Finset.sum_add_distrib,add_add_add_comm (X x.1 i) (X y.1 i)]

theorem extension (B : G × Bits →+ k) (X : G →+ V k) (D : J → V k)
    (hx : ∀ x, X x 0 = lam (B (x,0))) (hd : ∀ j, D j 0 = lam (B (0,unit j))) :
    ∃ Y : G × Bits →+ V k, (∀ z, Y z 0 = lam (B z)) ∧ (∀ x, Y (x,0) = X x) ∧
      ∀ j, Y (0,unit j) = D j := by
  refine ⟨extendX B X D,fun z => rfl,?_,?_⟩
  · intro x; funext i; by_cases q : i = 0 <;> simp [extendX,q,hx]
  · intro j; funext i; by_cases q : i = 0 <;> simp [extendX,q,hd,unit,Pi.single_apply]

theorem realize (B : G × Bits →+ k) (h : Good B) {g : G} (hg : g ≠ 0)
    (X : G →+ V k) (hx : ∀ x, X x 0 = lam (B (x,0))) (ha : X g = a (lam (B (g,0)))) :
    let l := lam (B (g,0))
    let U := fun j i => lam (B (0,unit (j,i)))
    let r := fun i => B (0,unit (3,i)) / B (g,0)
    let p := P l (U 3) r
    l ≠ 0 ∧ p 0 ≠ p 4 ∧ ∃ Y : G × Bits →+ V k, (∀ z, Y z 0 = lam (B z)) ∧
      (∀ x, Y (x,0) = X x) ∧ Y (g,0) = a l ∧
      ∀ i, Y (0,unit (0,i)) = b (U 0) i ∧ Y (0,unit (1,i)) = c (U 1) i ∧
           Y (0,unit (2,i)) = e (U 2) p i ∧ Y (0,unit (3,i)) = f (U 3) i := by
  intro l U r p
  let D : J → V k := fun j => ![b (U 0),c (U 1),e (U 2) p,f (U 3)] j.1 j.2
  obtain ⟨hl,hp⟩ := separate B h hg
  obtain ⟨Y,hY,o,n⟩ := extension B X D hx (by rintro ⟨j,i⟩; fin_cases j <;> fin_cases i <;> rfl)
  exact ⟨hl,hp,Y,hY,o,(o g).trans ha,fun i => ⟨n (0,i),n (1,i),n (2,i),n (3,i)⟩⟩

end LieCharTwo.TenTriples
