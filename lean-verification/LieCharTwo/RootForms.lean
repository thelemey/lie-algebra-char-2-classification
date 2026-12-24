import LieCharTwo.RankTwo
import LieCharTwo.FlagPairs
import LieCharTwo.IsotropicFlag
import LieCharTwo.OddPair

namespace LieCharTwo
open Module
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]

theorem swap_lie (K : Type*) [Field K] [CharP K 2] [LieAlgebra K L] (x y : L) :
    ⁅x, y⁆ = ⁅y, x⁆ := by
  rw [← lie_skew, neg_eq_of_add_eq_zero_left (double_zero K _)]

theorem twice_lie (K : Type*) [Field K] [CharP K 2] [LieAlgebra K L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅x, z⁆⁆ := by
  rw [leibniz_lie, add_assoc, double_zero K, add_zero]

namespace Frame
variable (T : Frame k L 2) {a b c : Index 2}

def move (x : T.X a) (e : a + b = c) : T.X b →ₗ[k] T.X c :=
  (ad k L x).toLinearMap.restrict (by
    intro v hv
    change ad k L x v ∈ T.X c
    rw [ad_apply, ← e]; exact T.bracket_mem x.2 hv)

def offDiag (x : T.X a) (e : a + b = c) (f : a + c = b) : End k (T.X b × T.X c) :=
  ((T.move x f).comp (LinearMap.snd k _ _)).prod ((T.move x e).comp (LinearMap.fst k _ _))

def adjust (a : Index 2) (r : L → k) (t : T.H) : End k (T.X a) :=
  T.move (a := 0) t (zero_add a) - r t • LinearMap.id

/-- The non-nilpotent input from Note 03 §4, with a single form on the direct sum.
No condition on its restriction to H or on the dimensions of the roots. -/
structure RootForms where
  B : LinearMap.BilinForm k L
  rho : Index 2 → L → k
  sym : ∀ x y, B x y = B y x
  alt : ∀ a, a ≠ 0 → (B.restrict (T.X a)).IsAlt
  nd : ∀ a, a ≠ 0 → (B.restrict (T.X a)).Nondegenerate
  inv : ∀ {a b : Index 2}, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ x ∈ T.X a, ∀ v ∈ T.X b,
    ∀ w ∈ T.X (a+b), B ⁅x,v⁆ w = B v ⁅x,w⁆
  invH : ∀ a, a ≠ 0 → ∀ t ∈ T.H, ∀ x ∈ T.X a, ∀ y ∈ T.X a, B ⁅t,x⁆ y = B x ⁅t,y⁆
  eval : ∀ {a b}, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ v ∈ T.X b, ∀ w ∈ T.X b, rho a ⁅v,w⁆ = B v w
  strict : ∀ a, a ≠ 0 → StrictFamily (T.adjust a (rho a))

variable {T}
namespace RootForms
variable (R : T.RootForms)
include R

theorem selfAdj (ha : a ≠ 0) (t : T.H) (x y : T.X a) :
    (R.B.restrict (T.X a)) (T.adjust a (R.rho a) t x) y =
    (R.B.restrict (T.X a)) x (T.adjust a (R.rho a) t y) := by
  change R.B (ad k L t x - R.rho a t • x.val) y = R.B x (ad k L t y - R.rho a t • y.val)
  simp only [ad_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    R.invH a ha _ t.2 _ x.2 _ y.2]

/-- Note 22 (2), obtained from Jacobi and invariance on three different roots. -/
theorem transfer (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) {x y v w : L}
    (hx : x ∈ T.X a) (hy : y ∈ T.X a) (hv : v ∈ T.X b) (hw : w ∈ T.X b) :
    R.B ⁅⁅x,y⁆,v⁆ w = R.B ⁅⁅v,w⁆,x⁆ y := by
  have add (i j : Index 2) : i + (i+j) = j := by revert i j; decide
  have zero (i j : Index 2) (h : i ≠ j) : i+j ≠ 0 := by revert i j; decide
  have diff (i j : Index 2) (h : j ≠ 0) : i ≠ i+j := by simpa
  rw [twice_lie k, twice_lie k v, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    R.inv ha (zero a b hab) (diff a b hb) _ hx _ (T.bracket_mem hy hv) _ (by rwa [add]),
    R.inv ha (zero a b hab) (diff a b hb) _ hy _ (T.bracket_mem hx hv) _ (by rwa [add]),
    R.inv hb (zero b a hab.symm) (diff b a ha) _ hv _ (T.bracket_mem hw hx) _ (by rwa [add]),
    R.inv hb (zero b a hab.symm) (diff b a ha) _ hw _ (T.bracket_mem hv hx) _ (by rwa [add]),
    swap_lie k w x, swap_lie k v y, swap_lie k v x, swap_lie k w y, R.sym ⁅x,w⁆]

theorem scalar_action (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (x y : T.X a)
    (h : ∀ t, (R.B.restrict (T.X a)) (T.adjust a (R.rho a) t x) y = 0)
    (v : L) (hv : v ∈ T.X b) : ⁅⁅x.val,y.val⁆,v⁆ = R.B x y • v := by
  have ht : ⁅⁅x.val,y.val⁆,v⁆ ∈ T.X b := by
    simpa using T.bracket_mem (a := 0) (T.same_mem_H x.2 y.2) hv
  let u : T.X b := ⟨⁅⁅x.val,y.val⁆,v⁆ - R.B x y • v, (T.X b).sub_mem ht ((T.X b).smul_mem _ hv)⟩
  suffices u = 0 from sub_eq_zero.mp (congrArg Subtype.val this)
  apply (R.nd b hb).1 u
  intro w
  have g := h ⟨⁅v,w.val⁆,T.same_mem_H hv w.2⟩
  change R.B (ad k L ⁅v,w.val⁆ x - R.rho a ⁅v,w.val⁆ • x.val) y = 0 at g
  change R.B (⁅⁅x.val,y.val⁆,v⁆ - R.B x y • v) w = 0
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, ad_apply,
    R.eval ha hb hab _ hv _ w.2, R.transfer ha hb hab x.2 y.2 hv w.2] at g ⊢
  simpa only [smul_eq_mul, mul_comm] using g

omit R in
theorem block_bracket (e : a+b=c) (f : a+c=b) (x y : T.X a) (s : k)
    (hb : ∀ v ∈ T.X b, ⁅⁅x.val,y.val⁆,v⁆ = s • v)
    (hc : ∀ v ∈ T.X c, ⁅⁅x.val,y.val⁆,v⁆ = s • v) (z : T.X b × T.X c) :
    T.offDiag x e f (T.offDiag y e f z) = T.offDiag y e f (T.offDiag x e f z) + s • z := by
  have aux (v : L) (h : ⁅⁅x.val,y.val⁆,v⁆ = s • v) :
      ad k L x (ad k L y v) = ad k L y (ad k L x v) + s • v := by
    rw [ad_apply, ad_apply, ad_apply, ad_apply, leibniz_lie, h, add_comm]
  exact Prod.ext (Subtype.ext (aux _ (hb _ z.1.2))) (Subtype.ext (aux _ (hc _ z.2.2)))

variable [FiniteDimensional k L]

theorem even (ha : a ≠ 0) : Even (T.mult a) :=
  (R.strict a ha).even (R.alt a ha) (R.nd a ha) (R.selfAdj ha)

/-- The operators are actual restrictions of adjoints, on the external sum of
both neighbours. No multiplicity equality is assumed. -/
theorem operators (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (e : a+b=c) (f : a+c=b) :
    ∃ x y : Fin (T.mult a / 2) → T.X a,
      FlagPairs (fun i => T.offDiag (x i) e f) (fun j => T.offDiag (y j) e f) := by
  have ab : a ≠ b := by rintro rfl; apply hc; rw [← e]; exact (by decide : ∀ i : Index 2, i+i = 0) a
  have ac : a ≠ c := by rintro rfl; apply hb; rw [← f]; exact (by decide : ∀ i : Index 2, i+i = 0) a
  obtain ⟨U,x,y,_,iso,stable,inU,pair⟩ :=
    (R.strict a ha).flag (R.alt a ha) (R.nd a ha) (R.selfAdj ha) (T.mult a / 2) (by unfold mult; omega)
  refine ⟨x,y,?_⟩
  intro i j hij z
  have act (w : T.X a) (h : ∀ t, (R.B.restrict (T.X a)) (T.adjust a (R.rho a) t (x i)) w = 0) :=
    block_bracket e f (x i) w (R.B (x i) w) (R.scalar_action ha hb ab _ _ h)
      (R.scalar_action ha hc ac _ _ h) z
  have g : R.B (x i) (x j) = 0 := iso (inU j) _ (inU i)
  have q : R.B (x i) (y j) = (if i = j then 1 else 0) := (pair i j hij).1
  constructor
  · simpa only [g, zero_smul, add_zero] using act (x j) (fun t => iso (inU j) _ (stable t _ (inU i)))
  · simpa only [q, ite_smul, one_smul, zero_smul] using act (y j) (pair i j hij).2

variable [LieAlgebra.IsSimple k L]

/-- The first pair realizes the toral action simultaneously on every neighbour. -/
theorem unit (ha : a ≠ 0) : ∃ x y : T.X a, ∀ b, b ≠ 0 → a ≠ b →
    ∀ v ∈ T.X b, ⁅⁅x.val,y.val⁆,v⁆ = v := by
  have pos : 0 < T.mult a := Nat.pos_of_ne_zero fun g =>
    T.rank_two_support a ha (Submodule.finrank_eq_zero.mp g)
  obtain ⟨_,x,y,_,_,_,_,pair⟩ :=
    (R.strict a ha).flag (R.alt a ha) (R.nd a ha) (R.selfAdj ha) 1 (by unfold mult at pos; omega)
  refine ⟨x 0,y 0,?_⟩
  intro b hb hab v hv
  have q : R.B (x 0) (y 0) = 1 := (pair 0 0 le_rfl).1
  rw [R.scalar_action ha hb hab _ _ (pair 0 0 le_rfl).2 _ hv, q, one_smul]

theorem uniform : T.Uniform := by
  intro b c hb hc _ _
  by_cases h : b = c
  · rw [h]
  have aux : ∀ i j : Index 2, i ≠ j → i+j ≠ 0 ∧ i+j+i = j ∧ i+j+j = i := by decide
  obtain ⟨ha,e,f⟩ := aux b c h
  have ab : b+c ≠ b := by simpa
  have ac : b+c ≠ c := by simpa
  obtain ⟨x,y,g⟩ := R.unit ha
  apply odd_pair_eq (T.move x e) (T.move y e) (T.move x f) (T.move y f)
  · intro v
    apply Subtype.ext
    change ad k L x (ad k L y v) + ad k L y (ad k L x v) = v.val
    simpa only [ad_apply, twice_lie k] using g b hb ab _ v.2
  · intro v
    apply Subtype.ext
    change ad k L x (ad k L y v) + ad k L y (ad k L x v) = v.val
    simpa only [ad_apply, twice_lie k] using g c hc ac _ v.2

variable [IsAlgClosed k]

omit [LieAlgebra.IsSimple k L] in
theorem flag (d : ℕ) (hd : T.Full d) : Even d ∧ 2^(d/2) ∣ 2*d := by
  let a : Index 2 := ![1,0]
  let b : Index 2 := ![0,1]
  let c : Index 2 := ![1,1]
  have ha : a ≠ 0 := by decide
  have hb : b ≠ 0 := by decide
  have hc : c ≠ 0 := by decide
  obtain ⟨_,_,p⟩ := R.operators ha hb hc (by decide) (by decide)
  have g := p.dvd
  rw [Module.finrank_prod] at g
  change 2^(T.mult a / 2) ∣ T.mult b + T.mult c at g
  rw [hd.2 a ha,hd.2 b hb,hd.2 c hc,← two_mul] at g
  exact ⟨hd.2 a ha ▸ R.even ha,g⟩

theorem bound : ∃ d ∈ ({2,4,8} : Finset ℕ), T.Full d := by
  obtain ⟨d,_,hd⟩ := T.rank_two_bound_of_flag R.uniform (fun d h => Or.inr (R.flag d h))
  obtain ⟨he,hp⟩ := R.flag d hd
  exact ⟨d,by rcases flag_arithmetic hd.1 he hp with e | e | e <;> simp [e],hd⟩

omit [IsAlgClosed k] in
/-- First conclusion of §3. Every element of the given toral basis is inner. -/
theorem inner (i : Fin 2) : T.op i ∈ LinearMap.range (ad k L) := by
  obtain ⟨a,ha,hi⟩ : ∃ a : Index 2, a ≠ 0 ∧ a i = 0 := by
    fin_cases i
    · exact ⟨![0,1], by decide⟩
    · exact ⟨![1,0], by decide⟩
  obtain ⟨x,y,p⟩ := R.unit ha
  let t := ⁅x.val,y.val⁆
  let D := ad k L t - T.op i
  have hD (v : L) (hv : v ∈ T.outside i) : D v = 0 := by
    have g : ⁅t,v⁆ = v := by
      refine Submodule.iSup_induction (fun a : Index 2 => ⨆ (_ : a i = 1), T.X a)
        (motive := fun z => ⁅t,z⁆ = z) hv ?_ (lie_zero t) ?_
      · intro u z hz
        refine Submodule.iSup_induction (fun _ : u i = 1 => T.X u)
          (motive := fun w => ⁅t,w⁆ = w) hz ?_ (lie_zero t) ?_
        · intro hu w hw
          exact p u (by rintro rfl; simp at hu) (by rintro rfl; simp [hi] at hu) w hw
        · intro r s hr hs; rw [lie_add, hr, hs]
      · intro r s hr hs; rw [lie_add, hr, hs]
    rw [T.outside_eq] at hv
    change ad k L t v - T.op i v = 0
    rw [ad_apply]
    rw [g, show T.op i v = v from sub_eq_zero.mp hv, sub_self]
  refine ⟨t, sub_eq_zero.mp (show D = 0 from ?_)⟩
  ext z
  have hz : z ∈ T.outside i ⊔ brackets (T.outside i) := by rw [T.outside_generates]; trivial
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, hD v hv, zero_add, LieDerivation.zero_apply]
  clear hz
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    rw [D.apply_lie_eq_add, hD _ hu, hD _ hv, zero_lie, lie_zero, add_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul s x _ hx => rw [map_smul, hx, smul_zero]

omit [LieAlgebra.IsSimple k L] in
/-- Last assertion of §4 for actual adjoints on the two neighbours. -/
theorem extreme (h : T.Full 8) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : a+b=c) (f : a+c=b) (U : Submodule k (T.X b × T.X c))
    (hu : ∀ x : T.X a, ∀ z ∈ U, T.offDiag x e f z ∈ U) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨x,y,g⟩ := R.operators ha hb hc e f
  apply g.irreducible _ U (fun i => hu (x i)) (fun i => hu (y i))
  rw [Module.finrank_prod]
  change T.mult b + T.mult c = 2^(T.mult a / 2)
  rw [h.2 a ha,h.2 b hb,h.2 c hc]
  decide

end RootForms
end Frame
end LieCharTwo
