import LieCharTwo.SpecialDerivation

namespace LieCharTwo.SpecialPencil

open Module FanoDirections PencilTable PencilLocal PencilNormal PencilSwitch PencilTwist
  PencilElimination SpecialShift SpecialGrading SpecialDerivation PencilPropagation

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I} (v : W i)
  (res : Note208.Result G h p) (hi : i ≠ 0) (b : Coeff G v)

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem transfer {u y : L} (hu : u ∈ W (i+j)) (hy : y ∈ W j) :
    G.χ i ⁅u,⁅(v : L),y⁆⁆ = G.χ i ⁅⁅(v : L),u⁆,y⁆ := by
  have t := G.close _ _ _ hu _ hy
  rw [add_assoc,PencilSwitch.cancel,add_zero] at t
  have e := diag G v.property t
  rw [leibniz_lie,map_add] at e
  exact ((neg_eq_of_add_eq_zero_right e).symm.trans (PencilTable.minus _))

omit [IsAlgClosed k] [FiniteDimensional k L] in
theorem pair_i (x y : W j) : G.χ i (pair b j x y) = a b j * G.χ i ⁅(x : L),(y : L)⁆ := by
  rw [pair,map_add,map_smul,smul_eq_mul,transfer v (G := G) (G.close _ _ _ v.property _ x.property) y.property,
    second (G := G) x.property,smul_lie,map_smul,smul_eq_mul,← add_mul,SpecialShift.square]

theorem d_pair (x y : W j) :
    G.χ i ⁅Note207.total G h p s ⁅(v : L),(x : L)⁆,⁅(v : L),(y : L)⁆⁆ =
      G.χ j (G.sqr v) * G.χ i ⁅(mainOp p j x : L),(y : L)⁆ +
      G.χ i ⁅⁅(v : L),⁅(mainOp p i v : L),(x : L)⁆⁆,(y : L)⁆ := by
  rw [transfer v (G := G) (Note207.preserve G h p s (G.close _ _ _ v.property _ x.property)) y.property,
    Note207.leibniz,Note207.value,Note207.value,lie_add,second (G := G) (mainOp p j x).property,
    add_lie,map_add,smul_lie,map_smul,smul_eq_mul,add_comm]

include res hi in
theorem delta_pair (x y : W j) :
    (move b s).χ i ⁅delta h p s v (iso b s j x),(iso b s j y : L)⁆ =
      a b j * G.χ i ⁅(mainOp p j x : L),(y : L)⁆ +
      G.χ i ⁅⁅(v : L),⁅(mainOp p i v : L),(x : L)⁆⁆,(y : L)⁆ := by
  let z : W j := mainOp p j x + (a b j)⁻¹ • (⟨_,belong h p v x.property⟩ : W j)
  have t : delta h p s v (iso b s j x) = iso b s j z := by
    rw [image,image,formula h p s v res hi b x.property,Note207.value]
    rfl
  rw [t]
  change form (spaces b s) (move b s).χ j i (iso b s j z) (iso b s j y) = _
  rw [SpecialGrading.neighbor]
  change a b j * G.χ i ⁅(mainOp p j x : L) + (a b j)⁻¹ • ⁅(v : L),⁅(mainOp p i v : L),(x : L)⁆⁆,(y : L)⁆ = _
  rw [add_lie,map_add,smul_lie,map_smul,smul_eq_mul,mul_add,mul_inv_cancel_left₀ (show a b j ≠ 0 from b.nz j)]

def label (j l : I) := p.β j l / p.β i j + b.c l + b.c j * (p.β i l / p.β i j)

theorem old (g : PencilLabels.Free j i l) (x y : W j) :
    G.χ l ⁅(x : L),(y : L)⁆ = p.β j l / p.β j i * G.χ i ⁅(x : L),(y : L)⁆ +
      (p.β j i ^ 2)⁻¹ * G.χ i ⁅Note207.total G h p s x,(y : L)⁆ := by
  rw [Note207.value]
  exact CentralRank.pencil G h p g x y

omit [CharP k 2] [IsAlgClosed k] [FiniteDimensional k L] in
theorem calc_label (A q c d e f m x y z : k) (sq : A^2 + q = A) (rel : c*A = q) :
    A^2 * (e*x + m*y) + ((d+e)*(q*x) + m*(q*y+z)) + f*(A*x) =
      (e+f+c*d)*(A*x) + m*(A*y+z) := by
  linear_combination (e*x+m*y)*sq - d*x*rel

include res hi in
theorem moved (g : PencilLabels.Free i j l) (x y : W j) :
    form (spaces b s) (move b s).χ j l (iso b s j x) (iso b s j y) =
      label h p v b j l * form (spaces b s) (move b s).χ j i (iso b s j x) (iso b s j y) +
      (p.β i j ^ 2)⁻¹ * (move b s).χ i ⁅delta h p s v (iso b s j x),(iso b s j y : L)⁆ := by
  have t := old h p s (permute _ _ _ g).2.2 (⟨_,G.close _ _ _ v.property _ x.property⟩ : W (i+j))
    (⟨_,G.close _ _ _ v.property _ y.property⟩ : W (i+j))
  dsimp only at t
  rw [PencilEdges.left,PencilEdges.left,p.diag,zero_add,p.sym j i,add_div,d_pair h p s v,
    transfer v (G := G) (G.close _ _ _ v.property _ x.property) y.property,second (G := G) x.property,
    smul_lie,map_smul,smul_eq_mul] at t
  rw [SpecialGrading.form_move,SpecialGrading.form_move,b.fixed,zero_mul,add_zero,pair_i,delta_pair h p s v res hi b,
    pair,map_add,map_smul,smul_eq_mul,t,old h p s (permute _ _ _ g).2.1,Note207.value,p.sym j i,label]
  apply calc_label _ _ _ _ _ _ _ _ _ _ (SpecialShift.square b j)
  rw [← b.eq,SpecialShift.a]
  ring

noncomputable def op (j : I) : End k (spaces b s j) :=
  (delta h p s v).restrict (fun _ hx => SpecialDerivation.preserve h p s v res hi b hx)

theorem nil (kill : Killed h p v) (x : spaces b s j) : op h p s v res hi b j (op h p s v res hi b j x) = 0 :=
  Subtype.ext (SpecialDerivation.nil h p s v res hi kill x)

theorem adj (x y : spaces b s j) :
    form (spaces b s) (move b s).χ j l (op h p s v res hi b j x) y =
      form (spaces b s) (move b s).χ j l x (op h p s v res hi b j y) := by
  have t := SpecialDerivation.tor h p s v res hi b (PencilSwitch.same (move b s) x.property y.property)
  rw [SpecialDerivation.leibniz] at t
  have u := congrArg ((move b s).χ l) t
  rw [map_add,map_zero] at u
  exact (neg_eq_of_add_eq_zero_left u).symm.trans (PencilTable.minus _)

theorem pencil (g : PencilLabels.Free i j l) (x y : spaces b s j) :
    form (spaces b s) (move b s).χ j l x y =
      label h p v b j l * form (spaces b s) (move b s).χ j i x y +
      (p.β i j ^ 2)⁻¹ * form (spaces b s) (move b s).χ j i (op h p s v res hi b j x) y := by
  obtain ⟨x,rfl⟩ := (iso b s j).surjective x
  obtain ⟨y,rfl⟩ := (iso b s j).surjective y
  exact moved h p s v res hi b g x y

omit [IsAlgClosed k] in
theorem sum (j l : I) : label h p v b (i+j) l = p.β i l / p.β i j + label h p v b j l := by
  rw [label,label,PencilEdges.left,p.add,p.diag,zero_add,b.add,b.fixed,zero_add,add_div]
  ring

end LieCharTwo.SpecialPencil
