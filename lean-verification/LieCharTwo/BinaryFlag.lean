import LieCharTwo.BinaryRadical

namespace LieCharTwo.Frame.Binary
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {a b c : Index n}

namespace Data
variable {β : Form n} (R : Data T β)

theorem adj_swap (h : β a b = 1) (ba : β.IsAlt) : β b a = 1 := by
  have e := ba (a+b)
  rw [map_add β,LinearMap.add_apply,map_add,map_add,ba a,ba b,h,zero_add,add_zero] at e
  exact (by decide : ∀ t : ZMod 2, 1 + t = 0 → t = 1) _ e

theorem adj_diff (h : β a b = 1) (ba : β.IsAlt) : a ≠ b := by
  rintro rfl; exact zero_ne_one ((ba a).symm.trans h)

include R

theorem selfAdj (ha : a ≠ 0) (t : T.H) (x y : T.X a) :
    (R.B.restrict (T.X a)) (adjust T a (R.r a) t x) y =
    (R.B.restrict (T.X a)) x (adjust T a (R.r a) t y) := by
  change R.B (ad k L t x - R.r a t • x.val) y = R.B x (ad k L t y - R.r a t • y.val)
  simp only [ad_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    R.invH ha _ t.2 _ x.2 _ y.2]

/-- Note 22 (2), obtained from Jacobi and invariance on three different roots. -/
theorem transfer (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) {x y v w : L}
    (hx : x ∈ T.X a) (hy : y ∈ T.X a) (hv : v ∈ T.X b) (hw : w ∈ T.X b) :
    R.B ⁅⁅x,y⁆,v⁆ w = R.B ⁅⁅v,w⁆,x⁆ y := by
  have add (i j : Index n) : i + (i+j) = j := twice i j
  have zero (i j : Index n) (h : i ≠ j) : i+j ≠ 0 := sum_ne h
  have diff (i j : Index n) (h : j ≠ 0) : i ≠ i+j := by simpa
  rw [twice_lie k, twice_lie k v, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    R.inv ha (zero a b hab) (diff a b hb) _ hx _ (T.bracket_mem hy hv) _ (by rwa [add]),
    R.inv ha (zero a b hab) (diff a b hb) _ hy _ (T.bracket_mem hx hv) _ (by rwa [add]),
    R.inv hb (zero b a hab.symm) (diff b a ha) _ hv _ (T.bracket_mem hw hx) _ (by rwa [add]),
    R.inv hb (zero b a hab.symm) (diff b a ha) _ hw _ (T.bracket_mem hv hx) _ (by rwa [add]),
    swap_lie k w x, swap_lie k v y, swap_lie k v x, swap_lie k w y, R.sym ⁅x,w⁆]

variable [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L]

theorem scalar_action (ha : a ≠ 0) (hb : b ≠ 0) (na : T.X a ≠ ⊥) (edge : β b a = 1) (x y : T.X a)
    (h : ∀ t, (R.B.restrict (T.X a)) (adjust T a (R.r a) t x) y = 0)
    (v : L) (hv : v ∈ T.X b) : ⁅⁅x.val,y.val⁆,v⁆ = R.B x y • v := by
  have ht : ⁅⁅x.val,y.val⁆,v⁆ ∈ T.X b := by
    simpa using T.bracket_mem (a := 0) (T.same_mem_H x.2 y.2) hv
  let u : T.X b := ⟨⁅⁅x.val,y.val⁆,v⁆ - R.B x y • v, (T.X b).sub_mem ht ((T.X b).smul_mem _ hv)⟩
  suffices u = 0 from sub_eq_zero.mp (congrArg Subtype.val this)
  apply (R.nondegenerate R.nonzero hb).1 u
  intro w
  have g := h ⟨⁅v,w.val⁆,T.same_mem_H hv w.2⟩
  change R.B (ad k L ⁅v,w.val⁆ x - R.r a ⁅v,w.val⁆ • x.val) y = 0 at g
  change R.B (⁅⁅x.val,y.val⁆,v⁆ - R.B x y • v) w = 0
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, ad_apply,
    R.eval hb ha na hv w.2,edge,map_one,mul_one, R.transfer ha hb (adj_diff edge R.ba).symm x.2 y.2 hv w.2] at g ⊢
  simpa only [smul_eq_mul, mul_comm] using g

omit R [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L] in
theorem block_bracket (e : a+b=c) (f : a+c=b) (x y : T.X a) (s : k)
    (hb : ∀ v ∈ T.X b, ⁅⁅x.val,y.val⁆,v⁆ = s • v)
    (hc : ∀ v ∈ T.X c, ⁅⁅x.val,y.val⁆,v⁆ = s • v) (z : T.X b × T.X c) :
    offDiag T x e f (offDiag T y e f z) = offDiag T y e f (offDiag T x e f z) + s • z := by
  have aux (v : L) (h : ⁅⁅x.val,y.val⁆,v⁆ = s • v) :
      ad k L x (ad k L y v) = ad k L y (ad k L x v) + s • v := by
    rw [ad_apply, ad_apply, ad_apply, ad_apply, leibniz_lie, h, add_comm]
  exact Prod.ext (Subtype.ext (aux _ (hb _ z.1.2))) (Subtype.ext (aux _ (hc _ z.2.2)))

theorem even (ha : a ≠ 0) (na : T.X a ≠ ⊥) : Even (T.mult a) :=
  (R.strict a ha na).even (R.alt a) (R.nondegenerate R.nonzero ha) (R.selfAdj ha)

/-- The operators are actual restrictions of adjoints, on the external sum of
both neighbours. No multiplicity equality is assumed. -/
theorem operators (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (na : T.X a ≠ ⊥) (ab : β b a = 1) (ac : β c a = 1) (e : a+b=c) (f : a+c=b) :
    ∃ x y : Fin (T.mult a / 2) → T.X a,
      FlagPairs (fun i => offDiag T (x i) e f) (fun j => offDiag T (y j) e f) := by
  obtain ⟨U,x,y,_,iso,stable,inU,pair⟩ :=
    (R.strict a ha na).flag (R.alt a) (R.nondegenerate R.nonzero ha) (R.selfAdj ha) (T.mult a / 2) (by unfold mult; omega)
  refine ⟨x,y,?_⟩
  intro i j hij z
  have act (w : T.X a) (h : ∀ t, (R.B.restrict (T.X a)) (adjust T a (R.r a) t (x i)) w = 0) :=
    block_bracket e f (x i) w (R.B (x i) w) (R.scalar_action ha hb na ab _ _ h)
      (R.scalar_action ha hc na ac _ _ h) z
  have g : R.B (x i) (x j) = 0 := iso (inU j) _ (inU i)
  have q : R.B (x i) (y j) = (if i = j then 1 else 0) := (pair i j hij).1
  constructor
  · simpa only [g, zero_smul, add_zero] using act (x j) (fun t => iso (inU j) _ (stable t _ (inU i)))
  · simpa only [q, ite_smul, one_smul, zero_smul] using act (y j) (pair i j hij).2

/-- The first pair realizes the toral action simultaneously on every neighbour. -/
theorem unit (ha : a ≠ 0) (na : T.X a ≠ ⊥) : ∃ x y : T.X a, ∀ b, b ≠ 0 → β b a = 1 →
    ∀ v ∈ T.X b, ⁅⁅x.val,y.val⁆,v⁆ = v := by
  have pos : 0 < T.mult a := Nat.pos_of_ne_zero fun g =>
    na (Submodule.finrank_eq_zero.mp g)
  obtain ⟨_,x,y,_,_,_,_,pair⟩ :=
    (R.strict a ha na).flag (R.alt a) (R.nondegenerate R.nonzero ha) (R.selfAdj ha) 1 (by unfold mult at pos; omega)
  refine ⟨x 0,y 0,?_⟩
  intro b hb hab v hv
  have q : R.B (x 0) (y 0) = 1 := (pair 0 0 le_rfl).1
  rw [R.scalar_action ha hb na hab _ _ (pair 0 0 le_rfl).2 _ hv, q, one_smul]

theorem shift (ab : β b a = 1) (na : T.X a ≠ ⊥) : T.mult b = T.mult (a+b) := by
  obtain ⟨hb,ha⟩ := adj_ne ab
  have ac : β (a+b) a = 1 := by rw [map_add β,LinearMap.add_apply,R.ba a,zero_add,ab]
  have hc := (adj_ne ac).1
  let c := a+b
  have e : a+b=c := rfl
  have f : a+c=b := twice a b
  obtain ⟨x,y,g⟩ := R.unit ha na
  apply odd_pair_eq (move T x e) (move T y e) (move T x f) (move T y f)
  · intro v
    apply Subtype.ext
    change ad k L x (ad k L y v) + ad k L y (ad k L x v) = v.val
    simpa only [ad_apply, twice_lie k] using g b hb ab _ v.2
  · intro v
    apply Subtype.ext
    change ad k L x (ad k L y v) + ad k L y (ad k L x v) = v.val
    simpa only [ad_apply, twice_lie k] using g c hc ac _ v.2

theorem adjacent (ab : β a b = 1) (na : T.X a ≠ ⊥) (nb : T.X b ≠ ⊥) : T.mult a = T.mult b := by
  rw [R.shift ab nb,add_comm]
  exact (R.shift (adj_swap ab R.ba) na).symm

/-- The nonzero character of b cannot vanish on every generating J_i outside
an arbitrary hyperplane. This also handles a non-full support. -/
theorem uniform : T.Uniform := by
  intro a b ha hb na nb
  by_contra ne
  have van : T.H ≤ LinearMap.ker (R.r b) := by
    apply reduce_H R.nd ha
    intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change R.r b ⁅x,y⁆ = 0
    by_cases bot : T.X i.val = ⊥
    · rw [bot,Submodule.mem_bot] at hx; simp [hx]
    have e : β i.val b = 0 := by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (β i.val b) with h | h
      · exact h
      · exact (ne ((R.adjacent i.2 na bot).trans (R.adjacent h bot nb))).elim
    rw [R.eval (adj_ne i.2).2 hb nb hx hy,e,map_zero,mul_zero]
  obtain ⟨adj,nj⟩ := R.adj b hb
  obtain ⟨x,y,g⟩ := R.unit (adj_ne adj).2 nj
  obtain ⟨v,hv,nv,h⟩ := R.line b hb nb
  have e : R.r b ⁅x.val,y.val⁆ = 0 := van (T.same_mem_H x.2 y.2)
  have q := h _ (T.same_mem_H x.2 y.2)
  rw [e,zero_smul,g b hb adj v hv] at q
  exact nv q

theorem flag (ha : a ≠ 0) (na : T.X a ≠ ⊥) :
    Even (T.mult a) ∧ 2^(T.mult a / 2) ∣ 2*T.mult a := by
  obtain ⟨adj,nj⟩ := R.adj a ha
  have ab := adj_swap adj R.ba
  have ac : β (a+R.j a) a = 1 := by rw [map_add β,LinearMap.add_apply,R.ba a,zero_add,ab]
  obtain ⟨_,_,p⟩ := R.operators ha (adj_ne adj).2 (adj_ne ac).1 na ab ac rfl (twice a (R.j a))
  have g := p.dvd
  rw [Module.finrank_prod] at g
  change 2^(T.mult a / 2) ∣ T.mult (R.j a) + T.mult (a+R.j a) at g
  rw [← R.shift ab na,← R.adjacent adj na nj,← two_mul] at g
  exact ⟨R.even ha na,g⟩

end Data

/-- Note 23 §5, including non-full supports. The pointwise projection hypothesis
and one non-nilpotent J_i suffice. No assumptions on the root forms or multiplicities. -/
theorem note23_five [FiniteDimensional k L] [IsAlgClosed k] [LieAlgebra.IsSimple k L]
    (rank : HasRank k L n) (nd : β.Nondegenerate) (ba : β.IsAlt) (p : Projects T β)
    (act : Active T) : T.Uniform ∧ ∃ d ∈ ({2,4,8} : Finset ℕ), Even d ∧ 2^(d/2) ∣ 2*d ∧
      (∀ a ∈ T.support, T.mult a = d) ∧ finrank k L = finrank k T.H + T.support.card * d := by
  obtain ⟨R⟩ := make rank nd ba p act
  obtain ⟨i,hi,_⟩ := act
  obtain ⟨adj,nj⟩ := R.adj i hi
  have hj := (adj_ne adj).2
  obtain ⟨ev,dvd⟩ := R.flag hj nj
  have pos : 0 < T.mult (R.j i) := Nat.pos_of_ne_zero fun e => nj (Submodule.finrank_eq_zero.mp e)
  have m (a) (ha : a ∈ T.support) : T.mult a = T.mult (R.j i) := by
    obtain ⟨h,n⟩ := (T.mem_support a).mp ha
    exact R.uniform a _ h hj n nj
  refine ⟨R.uniform,_,?_,ev,dvd,m,T.dim_support m⟩
  rcases flag_arithmetic pos ev dvd with h | h | h <;> simp [h]

end LieCharTwo.Frame.Binary
