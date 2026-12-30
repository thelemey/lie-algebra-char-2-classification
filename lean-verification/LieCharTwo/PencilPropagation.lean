import LieCharTwo.PencilCoordinates

namespace LieCharTwo.PencilPropagation

open Module FanoDirections PencilLabels PencilTwist PencilAction PencilPlanes PencilCoordinates

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {i j l : I}

abbrev Forms (k : Type*) {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (W : I → Submodule k L) := ∀ i, Family k (W i) i

variable (p : Forms k W)

/-- The three cyclic products on an ordered plane in the same coordinate. -/
structure Products (i j l : I) where
  xy : Mixed (op (p i) j l) (op (p j) i l) (op (p (i+j)) i l)
  yz : Mixed (op (p j) i l) (op (p (i+j)) i l) (op (p i) j l)
  zx : Mixed (op (p (i+j)) i l) (op (p i) j l) (op (p j) i l)
  bracket : ∀ x y, (xy.mul x y : L) = ⁅(x : L),(y : L)⁆

structure System : Prop where
  full : ∀ i, i ≠ 0 → Nontrivial (W i)
  act : ∀ i j l, PencilLabels.Free i j l → Nonempty (Products p i j l)

def Double (i : I) : Prop := ∃ j l, PencilLabels.Free i j l ∧
  ∃ t : Bit → k, Function.Injective t ∧ ∀ e, (op (p i) j l).HasEigenvalue (t e)

def Marked (i : I) (u : Bit → I → k) (X : Bit → Submodule k L) : Prop :=
  (∀ e a b, u e (a+b) = u e a + u e b) ∧ (∀ e, u e i = 0) ∧
  (i = 0 → (∀ e a, u e a = 0) ∧ (∀ e, X e = ⊥)) ∧
  (∀ j, Pair i j → ∀ e, u e j ≠ 0) ∧
  ∀ j l, PencilLabels.Free i j l →
    Function.Injective (fun e => u e l / u e j) ∧
    (∀ e, (op (p i) j l).HasEigenvalue (u e l / u e j)) ∧
    (∀ e, X e = ((op (p i) j l).maxGenEigenspace (u e l / u e j)).map (W i).subtype)

theorem mark (h : i ≠ 0 → Double p i) : ∃ u X, Marked p i u X := by
  by_cases z : i = 0
  · refine ⟨fun _ _ => 0,fun _ => ⊥,by simp [Marked,Pair,PencilLabels.Free,z]⟩
  obtain ⟨j,l,b,t,inj,ev⟩ := h z
  choose u ray val all using fun e => direction (p i) b (ev e)
  refine ⟨u,fun e => ((op (p i) j l).maxGenEigenspace (u e l / u e j)).map (W i).subtype,
    fun e => (ray e).add,fun e => (ray e).diag,by simp [z],fun r g e => (ray e).nz _ g,?_⟩
  intro r s g
  refine ⟨?_,fun e => all e _ _ (first g),fun e => ?_⟩
  · intro e f eq
    apply inj
    rw [← val,← val]
    exact distinguish g _ _ (ray e) (ray f) eq
  · dsimp only
    rw [invariant (p i) b g (ray e)]

set_option maxHeartbeats 6000000 in
theorem basis : ∀ i j : I, Pair i j → ∃ l, PencilLabels.Free i j l := by
  unfold Pair PencilLabels.Free
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
theorem permute : ∀ i j l : I, PencilLabels.Free i j l →
    PencilLabels.Free i l j ∧ PencilLabels.Free j i l ∧ PencilLabels.Free (i+j) i l := by
  unfold PencilLabels.Free
  decide +kernel

variable {p}

theorem spread [IsAlgClosed k] (sys : System p) (h : Double p i) (j : I) (ij : Pair i j) :
    Double p (i+j) := by
  obtain ⟨l,b⟩ := basis _ _ ij
  obtain ⟨u,X,_,_,_,_,g⟩ := mark p (i := i) (fun _ => h)
  obtain ⟨inj,ev,_⟩ := g _ _ b
  obtain ⟨m⟩ := sys.act _ _ _ b
  let := sys.full j ij.2.1
  obtain ⟨t,ht⟩ := End.exists_eigenvalue (op (p j) i l)
  refine ⟨i,l,(permute _ _ _ b).2.2,fun e => u e l / u e j + t,?_,fun e => translate m.xy (ev e) ht⟩
  exact fun _ _ e => inj (add_right_cancel e)

theorem everywhere [IsAlgClosed k] (sys : System p) (h : Double p i) :
    ∀ r, r ≠ 0 → Double p r := by
  have hi : i ≠ 0 := by obtain ⟨_,_,b,_⟩ := h; exact b.1
  intro r hr
  by_cases e : i = r
  · rwa [← e]
  have t := spread sys h (i+r) (flip (plus ⟨hi,hr,e⟩))
  rwa [show i+(i+r) = r from (show ∀ x y : I, x+(x+y) = y by decide) i r] at t

variable [IsAlgClosed k] [CharP k 2]

theorem small (sys : System p) (b : PencilLabels.Free i j l) :
    (labels (op (p i) j l)).card ≤ 2 := by
  have g := (permute _ _ _ b).1
  obtain ⟨m⟩ := sys.act _ _ _ b
  obtain ⟨n⟩ := sys.act _ _ _ g
  let := sys.full j b.2.1
  let := sys.full l g.2.1
  exact bound (undo (p i) (first b) (first g)) (undo (p i) (first g) (first b))
    m.xy m.yz m.zx n.xy n.yz n.zx

omit [IsAlgClosed k] [CharP k 2] [Field k] in
theorem exhaust (S : Finset k) (h : S.card ≤ 2) (f : Bit → k) (inj : Function.Injective f)
    (mem : ∀ a, f a ∈ S) : ∀ t ∈ S, ∃ a, t = f a := by
  classical
  have sub : Finset.univ.image f ⊆ S := Finset.image_subset_iff.mpr (fun x _ => mem x)
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ inj]; exact h)
  intro t ht
  rw [← eq,Finset.mem_image] at ht
  obtain ⟨a,_,ha⟩ := ht
  exact ⟨a,ha.symm⟩

theorem impossible_double (sys : System p) (h : Double p i) : False := by
  choose u X m using fun r => mark p (everywhere sys h r)
  apply PencilPlanes.impossible (u := u) (X := X) _ (fun r => (m r).1) (fun r => (m r).2.1)
    ((m 0).2.2.1 rfl).1 (fun r => (m r).2.2.2.1) ((m 0).2.2.1 rfl).2
  intro r s rs
  obtain ⟨l,b⟩ := basis _ _ rs
  obtain ⟨a⟩ := sys.act _ _ _ b
  obtain ⟨_,bs,bt⟩ := permute _ _ _ b
  obtain ⟨ir,er,xr⟩ := (m r).2.2.2.2 s l b
  obtain ⟨_,es,xs⟩ := (m s).2.2.2.2 r l bs
  obtain ⟨it,et,xt⟩ := (m (r+s)).2.2.2.2 r l bt
  refine ⟨⟨l,b,W r,W s,W (r+s),_,_,_,a.xy,a.bracket,er,es,?_,ir,xr,xs,xt⟩⟩
  exact fun t ht => exhaust _ (small sys bt) _ it (fun e => mem.mpr (et e)) t (mem.mpr ht)

/-- Note 206. One eigenvalue in every coordinate, with arbitrary Jordan blocks. -/
theorem unique (sys : System p) (b : PencilLabels.Free i j l) :
    ∃! t, (op (p i) j l).HasEigenvalue t := by
  let := sys.full i b.1
  obtain ⟨t,ht⟩ := End.exists_eigenvalue (op (p i) j l)
  refine ⟨t,ht,fun s hs => ?_⟩
  by_contra ne
  apply impossible_double (i := i) sys
  refine ⟨j,l,b,fun e => if e = 0 then s else t,?_,fun e => by dsimp only; split <;> assumption⟩
  have cases : ∀ e : Bit, e = 0 ∨ e = 1 := by decide
  intro x y he
  rcases cases x with rfl|rfl <;> rcases cases y with rfl|rfl <;> simp_all [Ne.symm ne]

end LieCharTwo.PencilPropagation
