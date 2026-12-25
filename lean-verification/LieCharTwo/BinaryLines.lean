import LieCharTwo.Hyperplane
import LieCharTwo.Sections

namespace LieCharTwo.Frame.Binary
open Module LinearMap
variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  {T : Frame k L n} {a b c : Index n}

variable (T)

def move (x : T.X a) (e : a + b = c) : T.X b →ₗ[k] T.X c :=
  (ad k L x).toLinearMap.restrict (by
    intro v hv
    change ad k L x v ∈ T.X c
    rw [ad_apply, ← e]; exact T.bracket_mem x.2 hv)

def offDiag (x : T.X a) (e : a + b = c) (f : a + c = b) : End k (T.X b × T.X c) :=
  ((move T x f).comp (LinearMap.snd k _ _)).prod ((move T x e).comp (LinearMap.fst k _ _))

def adjust (a : Index n) (r : L → k) (t : T.H) : End k (T.X a) :=
  move (a := 0) T t (zero_add a) - r t • LinearMap.id

variable {T}

def J (T : Frame k L n) (a : Index n) : Submodule k L := brackets (T.X a)

def Normal (T : Frame k L n) (U : Submodule k L) :=
  U ≤ T.H ∧ ∀ t ∈ T.H, ∀ u ∈ U, ⁅t,u⁆ ∈ U

theorem normal (a : Index n) : Normal T (J T a) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact T.same_mem_H hx hy
  · intro t ht u hu
    have g (v) (hv : v ∈ T.X a) : ⁅t,v⁆ ∈ T.X a := by simpa using T.bracket_mem (a := 0) ht hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hu
      rw [leibniz_lie]; exact Submodule.add_mem _ (pair_mem (g _ hx) hy) (pair_mem hx (g _ hy))
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx

/-- Pointwise spectral formulation of ρ(J_i) ⊆ k t_i. Neither the scalars nor
any choice of semisimple projections are assumed additive. -/
def Projects (T : Frame k L n) (β : Form n) : Prop :=
  ∀ i, i ≠ 0 → ∀ t ∈ J T i, ∃ r : k, ∀ b, ∀ x ∈ T.X b, x ≠ 0 →
    ∀ s : k, ⁅t,x⁆ = s • x → s = r * scalar k (β i b)

def Active (T : Frame k L n) : Prop :=
  ∃ i, i ≠ 0 ∧ ∃ t ∈ J T i, ¬IsNilpotent (ad k L t).toLinearMap

theorem adj_ne {β : Form n} (e : β a b = 1) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> intro h <;> simp [h] at e

variable [FiniteDimensional k L] [IsAlgClosed k]

theorem eigen (t : T.H) (hb : T.X b ≠ ⊥) :
    ∃ x ∈ T.X b, x ≠ 0 ∧ ∃ s : k, ⁅t.val,x⁆ = s • x := by
  have : Nontrivial (T.X b) := Submodule.nontrivial_iff_ne_bot.mpr hb
  obtain ⟨s,hs⟩ := End.exists_eigenvalue (move (a := 0) T t (zero_add b))
  obtain ⟨x,hx⟩ := hs.exists_hasEigenvector
  refine ⟨x,x.2,fun e => hx.2 (Subtype.ext e),s,?_⟩
  rw [← ad_apply (k := k)]
  exact congrArg Subtype.val hx.apply_eq_smul

variable {β : Form n}

theorem inter_nil (nd : β.Nondegenerate) (p : Projects T β) (ha : a ≠ 0) (hb : b ≠ 0)
    (ab : a ≠ b) {t : L} (ht : t ∈ J T a ⊓ J T b) {v : L} (hv : v ∈ T.X c) (nv : v ≠ 0)
    (s : k) (e : ⁅t,v⁆ = s • v) : s = 0 := by
  obtain ⟨r,hr⟩ := p a ha t ht.1
  obtain ⟨u,hu⟩ := p b hb t ht.2
  by_contra ns
  have fix (x : k) (y : ZMod 2) (g : s = x * scalar k y) : x = s := by
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) y with h | h
    · simp [h,ns] at g
    · simpa [h] using g.symm
  have er := fix r _ (hr c v hv nv s e)
  have eu := fix u _ (hu c v hv nv s e)
  subst r; subst u
  obtain ⟨i,hi,ni⟩ := detects T (β (a+b)) (fun h => sum_ne ab
    (nd.1 _ fun j => DFunLike.congr_fun h j))
  obtain ⟨x,hx,nx,f,hf⟩ := eigen (b := i) ⟨t,(normal a).1 ht.1⟩ ni
  have he := (scalar k).injective (mul_left_cancel₀ ns
    ((hr i x hx nx f hf).symm.trans (hu i x hx nx f hf)))
  rw [map_add,LinearMap.add_apply,he,show ∀ x : ZMod 2, x+x = 0 by decide] at hi
  exact zero_ne_one hi

def fixedPart (T : Frame k L n) (a : Index n) (U : Submodule k L) : Submodule k (T.X a) where
  carrier := {x | ∀ t ∈ U, ⁅t,x.val⁆ = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy t ht; simp [lie_add,hx t ht,hy t ht]
  smul_mem' := by intro s x hx t ht; simp [lie_smul,hx t ht]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem fixed_stable {U : Submodule k L} (hu : Normal T U) (t : T.H) (x : T.X a)
    (hx : x ∈ fixedPart T a U) : move (a := 0) T t (zero_add a) x ∈ fixedPart T a U := by
  intro u g
  change ⁅u,ad k L t x⁆ = 0
  rw [ad_apply,leibniz_lie,hx _ g,lie_zero,swap_lie k u,hx _ (hu.2 _ t.2 _ g),add_zero]

theorem common_fixed {U : Submodule k L} (hu : Normal T U)
    (h : ∀ t ∈ U, ∀ v ∈ T.X a, v ≠ 0 → ∀ s : k, ⁅t,v⁆ = s • v → s = 0) {P : Submodule k (T.X a)}
    (ne : P ≠ ⊥) (st : ∀ t : T.H, ∀ x ∈ P, move (a := 0) T t (zero_add a) x ∈ P) :
    P ⊓ fixedPart T a U ≠ ⊥ := by
  let N (u : U) := move (a := 0) T (b := a) ⟨u,hu.1 u.2⟩ (zero_add a)
  have ev (u : U) (x : T.X a) : (N u x).val = ⁅u.val,x.val⁆ := ad_apply _ _
  have g : StrictFamily N := by
    apply engel_strict
    · exact ⟨0,by ext x; simp [ev]⟩
    · exact fun t u => ⟨t+u,by ext x; simp [ev,add_lie]⟩
    · exact fun r t => ⟨r • t,by ext x; simp [ev,smul_lie]⟩
    · intro t u
      refine ⟨⟨⁅t.val,u.val⁆, hu.2 _ (hu.1 t.2) _ u.2⟩,?_⟩
      ext x
      change (N _ x).val = (N t (N u x)).val - (N u (N t x)).val
      simp only [ev]; rw [leibniz_lie t.val u.val,add_sub_cancel_right]
    · intro t
      apply nil_of_spectrum
      intro x nx s hs
      apply h t t.2 _ x.2 (fun e => nx (Subtype.ext e)) s
      rw [← ev t x,hs]; rfl
  obtain ⟨x,hx,nx,hg⟩ := g.step (P := P) (U := ⊥) (fun u => st ⟨u,hu.1 u.2⟩) (by simpa)
  intro eq
  apply nx
  rw [← eq]
  refine ⟨hx,fun t ht => ?_⟩
  exact (ev ⟨t,ht⟩ x).symm.trans (congrArg Subtype.val (show N ⟨t,ht⟩ x = 0 from hg _))

def Stable (T : Frame k L n) (a : Index n) (P : Submodule k (T.X a)) :=
  ∀ t : T.H, ∀ x ∈ P, move (a := 0) T t (zero_add a) x ∈ P

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem minimal (ne : T.X a ≠ ⊥) :
    ∃ P : Submodule k (T.X a), P ≠ ⊥ ∧ Stable T a P ∧
      ∀ Q : Submodule k (T.X a), Q ≠ ⊥ → Stable T a Q → finrank k P ≤ finrank k Q := by
  classical
  have : Nontrivial (T.X a) := Submodule.nontrivial_iff_ne_bot.mpr ne
  have ex : ∃ d : ℕ, ∃ P : Submodule k (T.X a), P ≠ ⊥ ∧ Stable T a P ∧ finrank k P = d :=
    ⟨_,⊤,top_ne_bot,fun _ _ _ => trivial,rfl⟩
  obtain ⟨P,hP,st,e⟩ := Nat.find_spec ex
  exact ⟨P,hP,st,fun Q hQ s => e.le.trans (Nat.find_min' ex ⟨Q,hQ,s,rfl⟩)⟩

variable [LieAlgebra.IsSimple k L]

omit [FiniteDimensional k L] [IsAlgClosed k] in
theorem reduce_H (nd : β.Nondegenerate) (ha : a ≠ 0) (S : Submodule k L)
    (le : ∀ i : Adj β a, J T i.val ≤ S) : T.H ≤ S := by
  apply layers T β nd ha (show β a 0 = 0 from map_zero _)
  intro i j e x hx y hy
  have g : i.val = j.val := by_contra fun h => sum_ne h e
  rw [← g] at hy
  exact le i (pair_mem hx hy)

/-- On a minimal H-submodule all distinct intersections act by zero. Two
applications of generation outside a hyperplane then kill [H,H]. -/
theorem root_line (nd : β.Nondegenerate) (ba : β.IsAlt) (p : Projects T β)
    (ha : a ≠ 0) (ne : T.X a ≠ ⊥) :
    ∃ r : L →ₗ[k] k, ∃ x ∈ T.X a, x ≠ 0 ∧ ∀ t ∈ T.H, ⁅t,x⁆ = r t • x := by
  obtain ⟨U,nu,st,small⟩ := minimal ne
  have kill {i j : Index n} (hi : i ≠ 0) (hj : j ≠ 0) (ij : i ≠ j) (x : U)
      (t : L) (ht : t ∈ J T i ⊓ J T j) : ⁅t,x.val.val⁆ = 0 := by
    let W := J T i ⊓ J T j
    have hw : Normal T W := ⟨inf_le_left.trans (normal i).1,fun t ht u hu =>
      ⟨(normal i).2 _ ht _ hu.1,(normal j).2 _ ht _ hu.2⟩⟩
    have ex := common_fixed hw (fun t ht _ hv nv => inter_nil nd p hi hj ij ht hv nv) nu st
    have dim := small _ ex (fun t y hy => ⟨st t y hy.1,fixed_stable hw t y hy.2⟩)
    have eq := Submodule.eq_of_le_of_finrank_le inf_le_left dim
    have g : x.val ∈ U ⊓ fixedPart T a W := eq.ge x.2
    exact g.2 _ ht
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr nu
  let F (t : T.H) : End k U := (move (a := 0) T t (zero_add a)).restrict (st t)
  have act (t : T.H) (x : U) : (F t x).val.val = ⁅t.val,x.val.val⁆ := ad_apply _ _
  have com (t u : T.H) (x : U) : F t (F u x) = F u (F t x) := by
    have g : ⁅⁅t.val,u.val⁆,x.val.val⁆ = 0 := by
      let K := LinearMap.ker (ad k L x.val.val).toLinearMap
      rw [swap_lie k ⁅t.val,u.val⁆,← ad_apply (k := k),swap_lie k t.val,← ad_apply (k := k) u.val]
      change t.val ∈ K.comap (ad k L u.val).toLinearMap
      apply reduce_H nd ha _ _ t.2
      intro i v hv
      change ad k L x.val.val (ad k L u.val v) = 0
      rw [ad_apply u.val,swap_lie k u.val,← ad_apply (k := k) v]
      change u.val ∈ K.comap (ad k L v).toLinearMap
      apply reduce_H nd (adj_ne i.2).2 _ _ u.2
      intro j w hw
      change ad k L x.val.val (ad k L v w) = 0
      rw [ad_apply,ad_apply,swap_lie k x.val.val]
      have ij : i.val ≠ j.val := fun e => zero_ne_one ((ba i.val).symm.trans ((congrArg (β i.val) e).trans j.2))
      apply kill (adj_ne i.2).2 (adj_ne j.2).2 ij
      exact ⟨by rw [swap_lie k]; exact (normal i.val).2 _ ((normal j.val).1 hw) _ hv,
        (normal j.val).2 _ ((normal i.val).1 hv) _ hw⟩
    apply Subtype.ext; apply Subtype.ext
    rw [act,act,act,act,leibniz_lie,g,zero_add]
  obtain ⟨x,nx,ev⟩ := common_vector F com
  let w := x.val.val
  have nw : w ≠ 0 := fun h => nx (Subtype.ext (Subtype.ext h))
  obtain ⟨l,hl⟩ : ∃ l : L →ₗ[k] k, l w = 1 := by
    let B := Basis.ofVectorSpace k L
    obtain ⟨i,hi⟩ : ∃ i, B.coord i w ≠ 0 := by
      by_contra! h
      apply nw; apply B.repr.injective; ext i; simpa using h i
    exact ⟨(B.coord i w)⁻¹ • B.coord i, by simp only [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hi]⟩
  let r := l.comp (ad k L w).toLinearMap
  have eq (t : L) : r t = l ⁅t,w⁆ := by
    change l (ad k L w t) = _
    rw [ad_apply,swap_lie k]
  refine ⟨r,w,x.val.2,nw,?_⟩
  · intro t ht
    obtain ⟨s,hs⟩ := ev ⟨t,ht⟩
    have g : ⁅t,w⁆ = s • w := (act ⟨t,ht⟩ x).symm.trans
      (congrArg (fun y : U => y.val.val) hs)
    rw [eq,g,map_smul,hl,smul_eq_mul,mul_one]

omit [LieAlgebra.IsSimple k L] in
theorem strict_of_line (rank : HasRank k L n) (ha : a ≠ 0) (r : L →ₗ[k] k)
    {v : L} (hv : v ∈ T.X a) (hn : v ≠ 0) (h : ∀ t ∈ T.H, ⁅t,v⁆ = r t • v) :
    StrictFamily (adjust T a r) := by
  have ev (t : T.H) (x : T.X a) : (adjust T a r t x).val = ⁅t.val,x.val⁆ - r t • x.val := by
    change ad k L t x - r t • x.val = _
    rw [ad_apply]
  apply engel_strict
  · refine ⟨0,?_⟩; ext x; simp [ev]
  · intro t u; refine ⟨t+u,?_⟩; ext x; simp [ev,add_lie,add_smul]; abel
  · intro c t; refine ⟨c • t,?_⟩; ext x; simp [ev,smul_lie,smul_sub,smul_smul]
  · intro t u
    have g := T.same_mem_H (a := 0) t.2 u.2
    have zero : r ⁅t.val,u.val⁆ = 0 := by
      apply (smul_eq_zero.mp (show r ⁅t.val,u.val⁆ • v = 0 from ?_)).resolve_right hn
      rw [← h _ g,twice_lie k,h _ u.2,h _ t.2,lie_smul,lie_smul,h _ t.2,h _ u.2,
        smul_comm,double_zero k]
    refine ⟨⟨⁅t.val,u.val⁆,g⟩,?_⟩
    ext x
    change (adjust T a r _ x).val = (adjust T a r t (adjust T a r u x)).val -
      (adjust T a r u (adjust T a r t x)).val
    simp only [ev,zero,zero_smul,sub_zero,lie_sub,lie_smul,smul_sub]
    rw [leibniz_lie,smul_comm (r t) (r u)]
    abel
  · intro t
    apply nil_of_spectrum
    intro x nx c hc
    have g : ad k L t x = (c + r t) • x.val := by
      rw [ad_apply,add_smul,← sub_eq_iff_eq_add,← ev,hc]; rfl
    have q := single rank (ad_central (S := T) t.2) ha x.2 hv
      (fun he => nx (Subtype.ext he)) hn g (show ad k L t v = r t • v by rw [ad_apply,h _ t.2])
    exact add_eq_right.mp q

end LieCharTwo.Frame.Binary
