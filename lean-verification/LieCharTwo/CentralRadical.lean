import LieCharTwo.CentralBlocks

namespace LieCharTwo.CentralRadical

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero CentralLie CentralSpace CentralBlocks PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) {i j l : I}

variable {x H : L} (hx : x ∈ W i) (ht : H ∈ W 0) (hi : G.χ i H = 0)
  (hj : G.χ j H = 1) (u : k)
  (row : ∀ a ∈ W i, ⁅x,a⁆ = G.χ j ⁅x,a⁆ • H)

omit [FiniteDimensional k L] [CharP k 2] in
include G in
theorem abelian {a b : L} (ha : a ∈ W 0) (hb : b ∈ W 0) : ⁅a,b⁆ = 0 := by
  have t := G.add _ ha 0 0
  rw [zero_add] at t
  rw [G.act _ ha _ _ hb,show G.χ 0 a = 0 by exact (add_left_cancel (t.symm.trans (add_zero _).symm)),zero_smul]

omit [FiniteDimensional k L] in
include hx ht hi row in
theorem component (ij : Pair i j) {r : I} (e : i+j = r) {y b c : L}
    (hy : y ∈ W j) (hb : b ∈ W j) (hc : c ∈ W r)
    (ker : ⁅x+u • H,b+c⁆ = 0) (act : ⁅x,c⁆ = u • b) :
    ⁅⁅x+u • H,y⁆,b+c⁆ = G.χ i ⁅y,b⁆ • (x+u • H) := by
  have yb := same G hy hb
  have yc : ⁅y,c⁆ ∈ W i := (line ij e).2.2.1 ▸ G.close _ _ _ hy _ hc
  have xy : ⁅x,y⁆ ∈ W r := e ▸ G.close _ _ _ hx _ hy
  have h : G.χ j ⁅x,⁅y,c⁆⁆ = u * G.χ i ⁅y,b⁆ := by
    have eq := G.add _ (same G hx yc) i j
    rw [diag G hx yc,zero_add,e] at eq
    rw [← eq,leibniz_lie,map_add,diag G xy hc,zero_add,act,lie_smul,map_smul,← e,G.add _ yb,
      diag G hy hb,add_zero,smul_eq_mul]
  rw [lie_lie,ker,lie_zero,sub_zero,lie_add,lie_add,add_lie,smul_lie,abelian G ht yb,smul_zero,
    add_zero,PencilJacobi.symm (k := k) x ⁅y,b⁆,G.act _ yb _ x hx,add_lie,smul_lie,G.act _ ht _ _ yc,
    hi,zero_smul,smul_zero,add_zero,row _ yc,h,smul_add,smul_smul,mul_comm]

variable (s : DirectSum.IsInternal W)

omit [FiniteDimensional k L] in
include G hx ht hi hj s row in
theorem coordinates (ij : Pair i j) {v : L} (hv : v ∈ eig (block W i j) (x+u • H) 0) :
    ∃ b ∈ W j, ∃ c ∈ W (i+j), v = b+c ∧
      (∀ y ∈ W j, ⁅⁅x+u • H,y⁆,v⁆ = G.χ i ⁅y,b⁆ • (x+u • H)) ∧
      (∀ z ∈ W (i+j), ⁅⁅x+u • H,z⁆,v⁆ = G.χ i ⁅z,c⁆ • (x+u • H)) := by
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hv.1
  have t := (line ij rfl).2.2.2.2
  have ker := hv.2.trans (zero_smul _ _)
  have ke := ker
  rw [lie_add,add_lie,add_lie,smul_lie,smul_lie,G.act _ ht _ _ hb,G.act _ ht _ _ hc,
    G.add _ ht,hi,zero_add,hj,one_smul,one_smul,add_comm ⁅x,c⁆,add_add_add_comm] at ke
  have a : ⁅x,b⁆ + u • c = u • b + ⁅x,c⁆ :=
    (neg_eq_of_add_eq_zero_right (twice (k := k) _)).symm.trans (neg_eq_of_add_eq_zero_right ke)
  have z : ⁅x,b⁆ + u • c = 0 := by
    apply Submodule.disjoint_def.mp (CentralBlocks.disjoint s (line ij rfl).1.2.2.symm)
    · exact (W _).add_mem (G.close _ _ _ hx _ hb) ((W _).smul_mem _ hc)
    rw [a]
    exact (W _).add_mem ((W _).smul_mem _ hb) (t ▸ G.close _ _ _ hx _ hc)
  have r : ⁅x,c⁆ = u • b := by
    rw [a,add_comm] at z
    exact (neg_eq_of_add_eq_zero_right (twice (k := k) _)).symm.trans (neg_eq_of_add_eq_zero_right z)
  have l : ⁅x,b⁆ = u • c :=
    (neg_eq_of_add_eq_zero_right (twice (k := k) _)).symm.trans (neg_eq_of_add_eq_zero_right z)
  have row' (a) (ha : a ∈ W i) : ⁅x,a⁆ = G.χ (i+j) ⁅x,a⁆ • H := by
    rw [G.add _ (same G hx ha),diag G hx ha,zero_add]
    exact row _ ha
  refine ⟨b,hb,c,hc,rfl,fun _ hy => component G hx ht hi u row ij rfl hy hb hc ker r,?_⟩
  intro w hw
  rw [add_comm b c] at ker ⊢
  exact component G hx ht hi u row' (PencilTwist.flip (plus ij)) t hw hc hb ker l

omit [FiniteDimensional k L] in
include G hx ht hi hj s row in
theorem heisenberg (ij : Pair i j)
    (left : (form W G.χ j i).Nondegenerate) (right : (form W G.χ (i+j) i).Nondegenerate)
    (nf : x + u • H ≠ 0)
    (im : ∀ a ∈ eig (block W i j) (x+u • H) 0, ∃ y ∈ block W i j, ⁅x+u • H,y⁆ = a)
    (into : ∀ y ∈ block W i j, ⁅x+u • H,y⁆ ∈ eig (block W i j) (x+u • H) 0) :
    let U := eig (block W i j) (x+u • H) 0
    (∀ a ∈ U, ∀ b ∈ U, ⁅a,b⁆ ∈ k ∙ (x+u • H)) ∧ (∀ a ∈ U, (∀ b ∈ U, ⁅b,a⁆ = 0) → a = 0) := by
  constructor
  · intro a ha b hb
    obtain ⟨v,hv,w,hw,_,p,q⟩ := coordinates G hx ht hi hj u row s ij hb
    obtain ⟨y,hy,rfl⟩ := im _ ha
    obtain ⟨m,hm,n,hn,rfl⟩ := Submodule.mem_sup.mp hy
    rw [lie_add,add_lie,p _ hm,q _ hn,← add_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  intro a ha r
  obtain ⟨v,hv,w,hw,e,p,q⟩ := coordinates G hx ht hi hj u row s ij ha
  have z : v = 0 := by
    have g := left.2 ⟨v,hv⟩ (fun y =>
      (smul_eq_zero.mp ((p y y.property).symm.trans
        (r _ (into _ ((le_sup_left : W j ≤ block W i j) y.property))))).resolve_right nf)
    exact congrArg Subtype.val g
  have t : w = 0 := by
    have g := right.2 ⟨w,hw⟩ (fun y =>
      (smul_eq_zero.mp ((q y y.property).symm.trans
        (r _ (into _ ((le_sup_right : W (i+j) ≤ block W i j) y.property))))).resolve_right nf)
    exact congrArg Subtype.val g
  rw [e,z,t,add_zero]

end LieCharTwo.CentralRadical
