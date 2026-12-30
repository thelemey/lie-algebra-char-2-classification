import LieCharTwo.GradedForm

namespace LieCharTwo.GradedLabels

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

variable {X : ∀ j : J G t, W j.val} (h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t)

variable (q : Atlas G p X) (j : J G t) (ha : G.χ a t = 1)

local notation "E" => range (N i)
variable (u v : range (N i))

include p in
theorem pencil_free (l : J G t) (e : j ≠ l) : PencilLabels.Free i (j.val+i) l.val := by
  have al := odd G p.data j.property.2 p.data.torus.2.1 rfl
  have jl : Pair j.val l.val := ⟨j.property.1,l.property.1,fun h => e (Subtype.ext h)⟩
  have ij := (even G p.data j.property.1 j.property.2).1
  have il := (even G p.data l.property.1 l.property.2).1
  have f : PencilLabels.Free i (j.val+i) l.val := by
    have g := line (PencilTwist.flip ij) rfl
    exact ⟨ij.1,g.1.2.1,il.2.1,g.1.2.2,fun e => zero_ne_one (l.property.2.symm.trans (e ▸ al)),il.2.2,
      by rw [add_left_comm,PencilSwitch.cancel,add_zero]; exact jl.2.2⟩
  exact f

theorem pencil_scale (l : J G t) (e : j ≠ l) (u v : E) :
    B G p q l u v = d (j.val+i) l.val * B G p q j u v := by
  have al := odd G p.data j.property.2 p.data.torus.2.1 rfl
  have f := pencil_free G p j l e
  let a := j.val+i
  let w : W a := ⟨Z G p q a v,wt G p q al v⟩
  have g : (w : L) ∈ (range (N a)).map (W a).subtype := by
    rw [← OddAtlas.inter G p al]; exact ⟨OddAtlas.mem G p q _ _,w.property⟩
  obtain ⟨y,hy,ey⟩ := g
  have n : N a w = 0 := by
    rw [← (show y = w from Subtype.ext ey)]
    exact mem_ker.mp (show y ∈ ker (N a) from (image G p.data p.rank al).2 ▸ hy)
  have r := p.data.chart.row a l.val f w n ⟨_,vwt G p q al u⟩
  change G.χ l.val ⁅Z G p q a v,V G p q a u⁆ = _ * G.χ i ⁅Z G p q a v,V G p q a u⁆ at r
  rw [← lie_skew,map_neg,map_neg,PencilTable.minus,PencilTable.minus] at r
  have h := G.add _ (GradedPair.tor G p q al u v) j.val i
  rw [GradedPair.van G p q al u v,eq_comm,← eq_neg_iff_add_eq_zero,PencilTable.minus] at h
  exact (GradedForm.eval G p q l al u v).symm.trans (r.trans (congrArg (_ * ·) (h.symm.trans (GradedForm.eval G p q j al u v))))

theorem proportional (l : J G t) : ∃ c : k, ∀ u v, B G p q l u v = c * B G p q j u v := by
  by_cases e : j = l
  · subst l; exact ⟨1,fun u v => (one_mul _).symm⟩
  exact ⟨d (j.val+i) l.val,pencil_scale G p q j l e⟩

structure Label (j : J G t) (w : L) : Prop where
  tor : w ∈ W 0
  zero : G.χ i w = 0
  unit : G.χ j.val w = 1
  nz : ∀ l : J G t, G.χ l.val w ≠ 0
  scale : ∀ (l : J G t) (u v : E), B G p q l u v = G.χ l.val w * B G p q j u v

include h in
theorem label : ∃ w, Label G p q j w := by
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide : 0 < finrank k E)
  obtain ⟨v,nv⟩ := exists_ne (0 : E)
  obtain ⟨u,e⟩ := GradedForm.dual G p h q j v nv
  have a := p.data.torus.2.1
  let w := H G p q u v i
  have f (l : J G t) (x y : E) : B G p q l x y = G.χ l.val w * B G p q j x y := by
    obtain ⟨c,t⟩ := proportional G p q j l
    change B G p q l x y = B G p q l u v * B G p q j x y
    rw [t,t,e,mul_one]
  refine ⟨w,GradedPair.tor G p q a u v,GradedPair.van G p q a u v,e,?_,f⟩
  intro l n
  obtain ⟨x,hx⟩ := GradedForm.dual G p h q l v nv
  rw [f,n,zero_mul] at hx
  exact zero_ne_one hx

variable {w : L} (d₀ : Label G p q j w)

include d₀ in
theorem parameter (l : J G t) (n : j.val ≠ l.val) : G.χ l.val w ≠ 0 ∧ G.χ l.val w ≠ 1 ∧
    G.χ (j.val+l.val) w = 1 + G.χ l.val w := by
  have jl : Pair j.val l.val := ⟨j.property.1,l.property.1,n⟩
  let m : J G t := ⟨j.val+l.val,(line jl rfl).1.2.1,by rw [G.add _ p.data.torus.1,j.property.2,l.property.2,zero_add]⟩
  have e := G.add _ d₀.tor j.val l.val
  rw [d₀.unit] at e
  refine ⟨d₀.nz l,fun h => d₀.nz m ?_,e⟩
  exact e.trans (by rw [h,PencilElimination.twice (k := k)])

omit [FiniteDimensional k L] in
include p ha in
theorem separate (hx : x ∈ W 0) (ax : G.χ a x = 0) (g : ∀ l : J G t, G.χ l.val x = 0) : x = 0 := by
  have even (b) (h : G.χ b t = 0) : G.χ b x = 0 := by
    by_cases n : b = 0
    · subst b
      have e := G.add _ hx 0 0
      rwa [zero_add,PencilElimination.twice (k := k)] at e
    exact g ⟨b,n,h⟩
  apply G.sep _ hx
  intro b
  rcases SpecialSizes.values G p.data.torus b with e|e
  · exact even _ e
  have f := even (b+a) (by rw [G.add _ p.data.torus.1,e,ha,PencilElimination.twice (k := k)])
  rwa [G.add _ hx,ax,add_zero] at f

include ha d₀ in
theorem diagonal : H G p q u v a = B G p q j u v • (w + G.χ a w • t) := by
  apply sub_eq_zero.mp
  apply separate G p ha ((W 0).sub_mem (GradedPair.tor G p q ha u v)
    ((W 0).smul_mem _ ((W 0).add_mem d₀.tor ((W 0).smul_mem _ p.data.torus.1))))
  · rw [map_sub,GradedPair.van G p q ha u v,map_smul,map_add,map_smul,ha,smul_eq_mul,smul_eq_mul,mul_one,
      PencilElimination.twice (k := k),mul_zero,sub_zero]
  intro l
  rw [map_sub,GradedForm.eval G p q l ha u v,d₀.scale,map_smul,map_add,map_smul,l.property.2,
    smul_zero,add_zero,smul_eq_mul,mul_comm,sub_self]

end LieCharTwo.GradedLabels
