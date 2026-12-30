import LieCharTwo.RechartParam

namespace LieCharTwo.RechartCoeff

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilTwist PencilElimination
  PencilPropagation PencilLocal PencilCoordinates SpecialShift SpecialGrading SpecialPencil RechartParam

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

set_option maxHeartbeats 1000000

variable (g : PencilLabels.Free i j l) (res : Note208.Result G h p)

include g in
theorem denom : asq (p.β i l / p.β i j) ≠ 0 := by
  obtain ⟨a,b,_,c,_⟩ := PencilEdges.nonzero p g
  apply RechartParam.nz (div_ne_zero b a)
  intro e
  apply c
  rw [(div_eq_one_iff_eq a).mp e,twice (k := k)]

include g in
theorem bit (x : I) :
    eta (p.β i l / p.β i j) (p.β i x / p.β i j) ^ 2 = eta (p.β i l / p.β i j) (p.β i x / p.β i j) := by
  let b := p.β i l / p.β i j
  let f (a : I) := eta b (p.β i a / p.β i j)
  have e (a c : I) : f (a+c) = f a+f c := by simp only [f,eta,p.add,add_div,RechartParam.sum]
  have z : f i = 0 := by simp [f,p.diag,eta,asq]
  have o : f j = 0 := by
    unfold f
    rw [div_self (p.nz _ _ (first g)),eta,asq,one_pow,twice (k := k),zero_div]
  have t : f l = 1 := div_self (denom h p g)
  have r := PencilPlanes.extend g (fun a => (f a)^2) f
    (fun a c => by rw [e,RechartParam.expand]) e (by simp [z]) (by simp [o])
    (by rw [t,one_pow])
  exact congrFun r x

include g res in
theorem vector (a : k) : ∃ v : W i, mainOp p i v = 0 ∧
    ∀ x, G.χ x (G.sqr v) = a * (p.β i x / p.β i j)^2 := by
  obtain ⟨_,eq,⟨w,m,nw⟩,H,t,zero,one,last,row⟩ := res _ _ _ g
  have n : mainOp p i w = 0 := LinearMap.mem_ker.mp (by rwa [← eq])
  have e : (fun x => G.χ x (G.sqr w)) = fun x => (table G h).q i j w * (p.β i x / p.β i j)^2 := by
    apply PencilPlanes.extend g
    · exact G.add _ (G.tor _ _ w.property)
    · intro x y; rw [p.add,add_div,RechartParam.expand,mul_add]
    · rw [p.diag,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact PencilSwitch.self G w.property
    · rw [div_self (p.nz _ _ (first g)),one_pow,mul_one] <;> rfl
    rw [(row w n).2,map_smul,smul_eq_mul,PencilSwitch.tor_square G t g.2.2.1,last]
  obtain ⟨u,b⟩ := PencilIsotropic.root (one_ne_zero : (1 : k) ≠ 0) 0 (-(a / (table G h).q i j w))
  rw [one_mul,zero_mul,add_zero,← sub_eq_add_neg,sub_eq_zero] at b
  refine ⟨u • w,by rw [map_smul,n,smul_zero],fun x => ?_⟩
  rw [Submodule.coe_smul_of_tower,G.scale,map_smul,smul_eq_mul,b,congrFun e x,← mul_assoc,div_mul_cancel₀ _ nw]

include g res in
theorem realize {r : k} (n : asq r ≠ 0) (d : asq r ≠ asq (p.β i l / p.β i j)) :
    ∃ (v : W i) (b : Coeff G v), mainOp p i v = 0 ∧
      ∀ a, b.c a = shift (p.β i l / p.β i j) r (p.β i a / p.β i j) := by
  obtain ⟨v,m,e⟩ := vector h p g res (asq (eta (p.β i l / p.β i j) r))
  let c (a : I) := shift (p.β i l / p.β i j) r (p.β i a / p.β i j)
  have add (a b : I) : c (a+b) = c a + c b := by simp only [c,p.add,add_div,additive]
  have z : c 0 = 0 := by simpa using add 0 0
  have f : c i = 0 := by simp only [c,p.diag,zero_div,RechartParam.zero]
  refine ⟨v,⟨c,add,z,f,fun x => (equation _ _ _ (bit h p g x)).trans (e x).symm,
    fun x => shift_ne (denom h p g) n d _ (bit h p g x)⟩,m,fun _ => rfl⟩

end LieCharTwo.RechartCoeff
