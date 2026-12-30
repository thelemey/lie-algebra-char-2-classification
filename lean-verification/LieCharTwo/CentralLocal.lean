import LieCharTwo.CentralRadical

namespace LieCharTwo.CentralLocal

open Module FanoDirections PencilTable PencilNormal PencilTwist PencilCoordinates PencilPropagation
  PencilSwitch PencilLocal PencilZero CentralLie CentralSpace CentralBlocks CentralRadical PencilElimination

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) (h : Regular G) {i j l : I}

variable (g : PencilLabels.Free i j l) (s : DirectSum.IsInternal W)
  (nd : (form W G.χ i j).Nondegenerate)
  (left : (form W G.χ j i).Nondegenerate) (right : (form W G.χ (i+j) i).Nondegenerate)

omit [CharP k 2] in
include left in
theorem diagonal (ij : Pair i j) : ∃ A ∈ W 0, G.χ i A = 1 := by
  let : Nontrivial (W j) := finrank_pos_iff.mp (by rw [G.dim j ij.2.1]; decide : 0 < finrank k (W j))
  obtain ⟨y,hy⟩ := exists_ne (0 : W j)
  obtain ⟨z,hz⟩ := CentralWitness.dual _ left y hy
  exact ⟨_,same G y.property z.property,hz⟩

omit [FiniteDimensional k L] in
include g in
theorem sep {a b : L} (ha : a ∈ W 0) (hb : b ∈ W 0) (ea : G.χ i a = G.χ i b)
    (eb : G.χ j a = G.χ j b) (ec : G.χ l a = G.χ l b) : a = b := by
  apply sub_eq_zero.mp
  have t := (W 0).sub_mem ha hb
  apply G.sep _ t
  intro r
  have z := G.add _ t 0 0
  rw [zero_add,twice (k := k)] at z
  have e : G.χ i (a-b) = 0 := by rw [map_sub,ea,sub_self]
  have f : G.χ j (a-b) = 0 := by rw [map_sub,eb,sub_self]
  have h : G.χ l (a-b) = 0 := by rw [map_sub,ec,sub_self]
  rcases PencilZero.span _ _ _ g r with h'|h'|h'|h'|h'|h'|h'|h' <;> rw [h'] <;>
    simp only [G.add _ t,e,f,h,z,add_zero]

variable {x H : L} (hx : x ∈ W i) (ht : H ∈ W 0) (hi : G.χ i H = 0)
  (hj : G.χ j H = 1) (u : k) (su : u^2 = G.χ j (G.sqr x))

omit [FiniteDimensional k L] in
include hx ht hi in
theorem square (a : I) (y : L) (hy : y ∈ block W i a) :
    ⁅x+u • H,⁅x+u • H,y⁆⁆ = (G.χ a (G.sqr x) + u^2 * (G.χ a H)^2) • y := by
  have xh : ⁅x,H⁆ = 0 := by rw [PencilJacobi.symm (k := k),G.act _ ht _ _ hx,hi,zero_smul]
  rw [CentralSpace.expand x H u xh,← G.restricted,scalar G (G.tor _ _ hx) (self G hx) a y hy,
    scalar G ht hi a y hy,lie_smul,scalar G ht hi a y hy,smul_smul,smul_smul,mul_assoc,← sq,add_smul]

omit [FiniteDimensional k L] in
include hx ht hi hj su in
theorem exterior (l : I) (y : L) (hy : y ∈ outside W i j l) :
    ⁅x+u • H,⁅x+u • H,y⁆⁆ = (G.χ l (G.sqr x) + u^2 * (G.χ l H)^2) • y := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  have t : G.χ (j+l) (G.sqr x) + u^2 * (G.χ (j+l) H)^2 = G.χ l (G.sqr x) + u^2 * (G.χ l H)^2 := by
    rw [G.add _ (G.tor _ _ hx),G.add _ ht,hj,← su,add_sq,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,
      zero_mul,zero_mul,add_zero,one_pow,mul_add,mul_one,add_add_add_comm,twice (k := k),zero_add]
  rw [lie_add,lie_add,square G hx ht hi u l v hv,square G hx ht hi u (j+l) w hw,t,smul_add]

variable (y : W i) (xy : ⁅x,(y : L)⁆ = H)

include g s hx ht hi hj su xy left in
theorem dims (t : k) (nt : t ≠ 0) (et : t^2 = G.χ l (G.sqr x) + u^2 * (G.χ l H)^2) :
    let f := x+u • H
    let U := eig (block W i j) f 0
    finrank k U = 8 ∧ finrank k (eig (outside W i j l) f t) = 16 ∧
      (∀ a ∈ U, ∃ v ∈ block W i j, ⁅f,v⁆ = a) ∧ (∀ v ∈ block W i j, ⁅f,v⁆ ∈ U) := by
  let f := x+u • H
  have st : Stable (block W i j) f := combine _ u (stays G _ hx (.inr rfl)) (stays G _ ht (.inl rfl))
  have q v (hv : v ∈ block W i j) : ⁅f,⁅f,v⁆⁆ = (0 : k)^2 • v := by
    rw [square G hx ht hi u j v hv,hj,one_pow,mul_one,su,twice (k := k),zero_pow (by decide : 2 ≠ 0)]
  have fy : ⁅f,(y : L)⁆ = H := by
    unfold f
    rw [add_lie,xy,smul_lie,G.act _ ht _ _ y.property,hi,zero_smul,smul_zero,add_zero]
  obtain ⟨du,im⟩ := half _ f 0 st q y (stays G _ y.property (.inr rfl))
    (fun v hv => by rw [fy,scalar G ht hi j v hv.1,hj,one_smul])
  rw [inner G s (first g)] at du
  obtain ⟨A,hA,a⟩ := diagonal G left (first g)
  have fa : ⁅f,A + u • (y : L)⁆ = f := by
    rw [lie_add,lie_smul,fy,PencilJacobi.symm (k := k) f A]
    unfold f
    rw [lie_add,G.act _ hA _ _ hx,a,one_smul,lie_smul,abelian G hA ht,smul_zero,add_zero]
  have dv := outer (outside W i j l) f t (combine _ u (out G _ _ hx (.inr rfl)) (out G _ _ ht (.inl rfl)))
    (fun v hv => et.symm ▸ exterior G hx ht hi hj u su l v hv) nt _
    (combine _ u (out G _ _ hA (.inl rfl)) (out G _ _ y.property (.inr rfl))) fa
  rw [external G s g] at dv
  refine ⟨by change finrank k (eig _ f 0) = 8; omega,by change finrank k (eig _ f t) = 16; omega,?_,?_⟩
  · simpa only [zero_smul,add_zero] using im
  exact fun v hv => ⟨st _ hv,by simpa only [zero_pow (by decide : 2 ≠ 0),zero_smul] using q v hv⟩

variable [IsAlgClosed k] (N : End k (W i)) (sqN : ∀ a, N (N a) = 0)
  (adj : ∀ a b, form W G.χ i j (N a) b = form W G.χ i j a (N b))
  (d c : k) (nc : c ≠ 0)
  (pencil : ∀ a b, form W G.χ i l a b = d * form W G.χ i j a b + c * form W G.χ i j (N a) b)

set_option maxHeartbeats 1500000 in
include g s nd left right sqN adj nc pencil in
theorem test (x : W i) (nx : x ≠ 0) (kx : N x = 0)
    (rk : 2 < finrank k (LinearMap.range N) ∨ (x ∉ LinearMap.range N ∧ N ≠ 0)) :
    G.χ l (G.sqr x) = d^2 * G.χ j (G.sqr x) := by
  obtain ⟨y,hy⟩ := CentralWitness.dual _ nd x nx
  let H := ⁅(x : L),(y : L)⁆
  have ht := same G x.property y.property
  have hi := diag G x.property y.property
  have hj : G.χ j H = 1 := hy
  have a (v : W i) : G.χ l ⁅(x : L),(v : L)⁆ = d * G.χ j ⁅(x : L),(v : L)⁆ := by
    change form W G.χ i l x v = d * form W G.χ i j x v
    rw [pencil,kx,map_zero,LinearMap.zero_apply,mul_zero,add_zero]
  have hl : G.χ l H = d := (a y).trans (by rw [show G.χ j ⁅(x : L),(y : L)⁆ = 1 from hj,mul_one])
  have row (v) (hv : v ∈ W i) : ⁅(x : L),v⁆ = G.χ j ⁅(x : L),v⁆ • H := by
    apply sep G g (same G x.property hv) ((W 0).smul_mem _ ht)
    · rw [map_smul,hi,smul_zero,diag G x.property hv]
    · rw [map_smul,hj,smul_eq_mul,mul_one]
    · rw [map_smul,hl,smul_eq_mul,mul_comm]
      exact a ⟨v,hv⟩
  obtain ⟨u,su⟩ := IsAlgClosed.exists_pow_nat_eq (G.χ j (G.sqr x)) (by decide : 0 < 2)
  obtain ⟨t,et⟩ := IsAlgClosed.exists_pow_nat_eq (G.χ l (G.sqr x) + u^2 * (G.χ l H)^2) (by decide : 0 < 2)
  by_contra bad
  have nt : t ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0),su,hl,mul_comm] at et
    exact bad ((neg_eq_of_add_eq_zero_right (twice (k := k) _)).symm.trans (neg_eq_of_add_eq_zero_right et.symm))
  let f := (x : L) + u • H
  have hxv (v) (hv : v ∈ W i) : ⁅H,v⁆ = 0 := by rw [G.act _ ht _ _ hv,hi,zero_smul]
  have nf : f ≠ 0 := by
    intro z
    have e : ⁅f,(y : L)⁆ = H := by unfold f; rw [add_lie,smul_lie,hxv _ y.property,smul_zero,add_zero]
    rw [z,zero_lie] at e
    rw [← e,map_zero] at hj
    exact zero_ne_one hj
  obtain ⟨du,dv,im,into⟩ := dims G g s left x.property ht hi hj u su y rfl t nt et
  obtain ⟨sp,rad⟩ := heisenberg G x.property ht hi hj u row s (first g) left right nf im into
  let U := eig (block W i j) f 0
  let K := eig (outside W i j l) f t
  have st : ∀ a ∈ U, Stable K a := fun a ha => stable _ _ _ (cross G l _ ha.1) (ha.2.trans (zero_smul _ _))
  have fh : ⁅f,H⁆ = 0 := by
    unfold f
    rw [add_lie,smul_lie,lie_self,smul_zero,add_zero,PencilJacobi.symm (k := k),hxv _ x.property]
  have sym (b v : W i) : form W G.χ i j b v = form W G.χ i j v b := by
    exact congrArg (G.χ j) (PencilJacobi.symm (k := k) b.val v.val)
  refine CentralLie.exclude (W i) U K f st sp t nt _ N nd sym adj sqN x nx kx rk (G.dim i (first g).1)
    du dv nf (fun _ hy => hy.2) rad H (stable _ _ _ (out G _ _ ht (.inl rfl)) fh)
    (fun v hv => by rw [scalar G ht hi j v hv.1,hj,one_smul]) hxv (fun b => G.χ j (G.sqr b)) ?_ ?_ ?_ ?_
  · intro b v hv
    rw [← G.restricted,scalar G (G.tor _ _ b.property) (self G b.property) j v hv.1]
  · intro b w v hv
    exact scalar G (same G b.property w.property) (diag G b.property w.property) j v hv.1
  · intro b hb
    have t' : ⁅f,(b : L)⁆ = 0 := by
      unfold f
      rw [add_lie,smul_lie,hxv _ b.property,smul_zero,add_zero]
      exact (row _ b.property).trans (by rw [show G.χ j ⁅(x : L),(b : L)⁆ = 0 from hb,zero_smul])
    exact ⟨(PencilJacobi.symm (k := k) _ _).trans t',stable _ _ _ (stays G _ b.property (.inr rfl)) t',
      stable _ _ _ (out G _ _ b.property (.inr rfl)) t'⟩
  intro b w bw nb
  refine ⟨form W G.χ i l b w,?_,fun v hv => central G (same G b.property w.property)
    (diag G b.property w.property) (i := i) (j := j) bw l v hv.1⟩
  rw [pencil,bw,mul_zero,zero_add]
  exact mul_ne_zero nc nb

/- Note 208, (2). Only the three forms on the chosen plane must be regular. -/
include g s nd left right sqN adj nc pencil in
theorem all (nz : N ≠ 0) (x : W i) (kx : N x = 0) :
    G.χ l (G.sqr x) = d^2 * G.χ j (G.sqr x) := by
  have t := test G g s nd left right N sqN adj d c nc pencil
  by_cases z : x = 0
  · have a := G.scale 0 (0 : L)
    simp at a
    simp [z,a]
  by_cases r : 2 < finrank k (LinearMap.range N)
  · exact t x z kx (.inl r)
  have w (v : W i) (kv : N v = 0) (ex : v ∉ LinearMap.range N) :
      G.χ l (G.sqr v) = d^2 * G.χ j (G.sqr v) :=
    t v (fun h => ex (h.symm ▸ (LinearMap.range N).zero_mem)) kv (.inr ⟨ex,nz⟩)
  by_cases ex : x ∉ LinearMap.range N
  · exact w _ kx ex
  push Not at ex
  obtain ⟨v,hv,ev⟩ : ∃ v ∈ LinearMap.ker N, v ∉ LinearMap.range N := by
    by_contra! h
    have e := Submodule.finrank_mono (show LinearMap.ker N ≤ LinearMap.range N from fun _ h' => h _ h')
    have b := N.finrank_range_add_finrank_ker
    rw [G.dim i (first g).1] at b
    omega
  have u := w (x+v) (by rw [map_add,kx,LinearMap.mem_ker.mp hv,add_zero]) (by
    intro a
    exact ev (by simpa using (LinearMap.range N).sub_mem a ex))
  have a : form W G.χ i j x v = 0 := by
    obtain ⟨b,rfl⟩ := ex
    rw [adj,LinearMap.mem_ker.mp hv,map_zero]
  have b : form W G.χ i l x v = 0 := by rw [pencil,a,kx,map_zero,LinearMap.zero_apply]; ring
  change G.χ j ⁅(x : L),(v : L)⁆ = 0 at a
  change G.χ l ⁅(x : L),(v : L)⁆ = 0 at b
  rw [Submodule.coe_add,G.pol,map_add,map_add,map_add,map_add,a,b,add_zero,add_zero,mul_add,
    w v (LinearMap.mem_ker.mp hv) ev] at u
  exact add_right_cancel u

end LieCharTwo.CentralLocal
