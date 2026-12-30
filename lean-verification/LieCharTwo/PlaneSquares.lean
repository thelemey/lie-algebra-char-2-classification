import LieCharTwo.PlaneParity

namespace LieCharTwo.PlaneSquares

open Module LinearMap FanoDirections FullEight DualAxes PlaneParity

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {a b : I} {x y : L}

theorem diagonalize (D : LieDerivation k L L) (m : D ∈ Submodule.span k (Set.range T.op)) :
    ∃ c : I → k, (∀ a b, c (a+b) = c a + c b) ∧ ∀ a, ∀ w ∈ T.X a, D w = c a • w := by
  induction m using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact ⟨fun a => scalar k (a i),by intros; simp,fun _ _ h => h i⟩
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | add u v _ _ a b =>
    obtain ⟨c,e,h⟩ := a
    obtain ⟨d,f,g⟩ := b
    exact ⟨fun i => c i+d i,fun i j => by dsimp only; rw [e,f]; ring,
      fun i w m => by dsimp only; rw [LieDerivation.add_apply,h _ _ m,g _ _ m,add_smul]⟩
  | smul a u _ b =>
    obtain ⟨c,e,h⟩ := b
    exact ⟨fun j => a*c j,fun i j => by dsimp only; rw [e,mul_add],
      fun i w m => by dsimp only; rw [LieDerivation.smul_apply,h _ _ m,smul_smul]⟩

theorem interpolate (c : I → k) (add : ∀ a b, c (a+b) = c a + c b) :
    ∃ v ∈ T.H, ∃ d : k, (∀ a, inside z a → c a = p.χ a v) ∧
      ∀ a, ¬ inside z a → c a = p.χ a v + d := by
  let v := c z.i • z.t + c z.j • z.h
  have m : v ∈ T.H := T.H.add_mem (T.H.smul_mem _ z.tm) (T.H.smul_mem _ z.hm)
  have f : p.χ z.i v = c z.i := by simp [v,z.it,z.ih]
  have g : p.χ z.j v = c z.j := by simp [v,z.jt,z.jh]
  have e (a) (ha : inside z a) : c a = p.χ a v := by
    rcases ha with rfl|rfl|rfl|rfl
    · have u := add 0 0
      rw [zero_add] at u
      rw [InvariantEight.trivial_weight p m]
      exact (add_left_cancel ((add_zero (c 0)).trans u)).symm
    · exact f.symm
    · exact g.symm
    rw [add,p.add _ m,f,g]
  obtain ⟨b,hb⟩ := outside z
  refine ⟨v,m,c b - p.χ b v,e,fun a ha => ?_⟩
  have r := e (a+b) ((parity _ _ z.pair a b).mpr (iff_of_false ha hb))
  rw [add,p.add _ m] at r
  linear_combination r - PencilElimination.twice (k := k) (c b) +
    PencilElimination.twice (k := k) (p.χ b v)

def Acts (x v : L) (d : k) : Prop :=
  (∀ w ∈ plus z, ⁅x,⁅x,w⁆⁆ = ⁅v,w⁆) ∧ ∀ w ∈ minus z, ⁅x,⁅x,w⁆⁆ = ⁅v,w⁆ + d • w

theorem on_weight (hx : x ∈ T.X a) : ∃ v ∈ T.H, ∃ d, Acts z x v d := by
  obtain ⟨c,e,h⟩ := diagonalize (T := T) _ (p.self _ (Frame.square_central hx))
  obtain ⟨v,m,d,u,g⟩ := interpolate z c e
  have f (i) (w : L) (hw : w ∈ T.X i) : ⁅x,⁅x,w⁆⁆ = c i • w := by simpa only [square_apply,ad_apply] using h i w hw
  refine ⟨v,m,d,?_,?_⟩
  · intro w hw
    refine Submodule.iSup_induction (fun i : {i // inside z i} => T.X i.val)
      (motive := fun y => ⁅x,⁅x,y⁆⁆ = ⁅v,y⁆) hw ?_ (by simp) ?_
    · intro i y hy; rw [f _ _ hy,u _ i.property,p.act _ m _ _ hy]
    intro y r hy hr; rw [lie_add,lie_add,lie_add,hy,hr]
  intro w hw
  refine Submodule.iSup_induction (fun i : {i // ¬ inside z i} => T.X i.val)
    (motive := fun y => ⁅x,⁅x,y⁆⁆ = ⁅v,y⁆ + d • y) hw ?_ (by simp) ?_
  · intro i y hy; rw [f _ _ hy,g _ i.property,p.act _ m _ _ hy,add_smul]
  intro y r hy hr
  rw [lie_add,lie_add,lie_add,hy,hr,smul_add,add_add_add_comm]

include k in
theorem polar (x y w : L) :
    ⁅x+y,⁅x+y,w⁆⁆ = ⁅x,⁅x,w⁆⁆ + ⁅y,⁅y,w⁆⁆ + ⁅⁅x,y⁆,w⁆ := by
  simp only [add_lie,lie_add]
  rw [leibniz_lie x y w]
  have t := double_zero k ⁅y,⁅x,w⁆⁆
  calc
    _ = ⁅x,⁅x,w⁆⁆ + ⁅y,⁅y,w⁆⁆ + ⁅⁅x,y⁆,w⁆ + (⁅y,⁅x,w⁆⁆ + ⁅y,⁅x,w⁆⁆) := by ac_rfl
    _ = _ := by rw [t,add_zero]

theorem add {v r : L} {d e : k} (a : Acts z x v d) (b : Acts z y r e) :
    Acts z (x+y) (v+r+⁅x,y⁆) (d+e) := by
  constructor
  · intro w hw; rw [polar (k := k),a.1 _ hw,b.1 _ hw,add_lie,add_lie]
  intro w hw; rw [polar (k := k),a.2 _ hw,b.2 _ hw,add_lie,add_lie,add_smul]; ac_rfl

theorem all (hx : x ∈ plus z) : ∃ v ∈ plus z, ∃ d, Acts z x v d := by
  suffices g : x ∈ plus z ∧ ∃ v ∈ plus z, ∃ d, Acts z x v d from g.2
  refine Submodule.iSup_induction (fun i : {i // inside z i} => T.X i.val)
    (motive := fun y => y ∈ plus z ∧ ∃ v ∈ plus z, ∃ d, Acts z y v d) hx ?_ ?_ ?_
  · intro i y hy
    obtain ⟨v,m,d,f⟩ := on_weight z hy
    exact ⟨part (T := T) i.property hy,v,part (T := T) (origin z) m,d,f⟩
  · exact ⟨Submodule.zero_mem _,0,Submodule.zero_mem _,0,by simp [Acts]⟩
  rintro y r ⟨hy,v,m,d,f⟩ ⟨hr,u,n,e,g⟩
  exact ⟨(plus z).add_mem hy hr,_,(plus z).add_mem ((plus z).add_mem m n) (even z hy hr),_,add z f g⟩

end LieCharTwo.PlaneSquares
