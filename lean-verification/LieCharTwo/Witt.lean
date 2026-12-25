import LieCharTwo.DimensionsTwo
import LieCharTwo.BinaryFlag

namespace LieCharTwo.Witt
open Module LinearMap
variable {k : Type*} [Field k] [CharP k 2]

abbrev V (k : Type*) := Fin 3 → k

def cross (x y : V k) : V k := ![x 1*y 2+x 2*y 1,x 2*y 0+x 0*y 2,x 0*y 1+x 1*y 0]

local instance ring : LieRing (V k) where
  bracket := cross
  add_lie x y z := by ext i; fin_cases i <;> simp [cross] <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp [cross] <;> ring
  lie_self x := by ext i; fin_cases i <;> simp [cross] <;> rw [mul_comm,← two_mul,show (2 : k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul]
  leibniz_lie x y z := by
    change cross x (cross y z) = cross (cross x y) z + cross y (cross x z)
    have h : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    ext i; fin_cases i <;> simp [cross] <;> ring_nf <;> simp [h]

local instance alg : LieAlgebra k (V k) where
  lie_smul r x y := by change cross x (r • y) = r • cross x y; ext i; fin_cases i <;> simp [cross] <;> ring

theorem table (x y : V k) : ⁅x,y⁆ = ![x 1*y 2+x 2*y 1,x 2*y 0+x 0*y 2,x 0*y 1+x 1*y 0] := rfl

def e (k : Type*) [Field k] (i : Fin 3) : V k := Pi.single i 1

omit [CharP k 2] in
theorem expand (x : V k) : x = x 0 • e k 0 + x 1 • e k 1 + x 2 • e k 2 := by
  ext i; fin_cases i <;> simp [e]

theorem isolate (x : V k) {i j : Fin 3} (ne : i ≠ j) :
    ⁅e k i,⁅e k j,x⁆⁆ = x i • e k j := by
  ext l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [table,e]

theorem simple (k : Type*) [Field k] [CharP k 2] : LieAlgebra.IsSimple k (V k) := by
  constructor
  · intro U
    by_cases h : U = ⊥
    · exact .inl h
    right
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show U.toSubmodule ≠ ⊥ from
      fun g => h (by ext v; change v ∈ U.toSubmodule ↔ _; rw [g]; rfl))
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun h => nx (funext h))
    have other (j : Fin 3) (ij : i ≠ j) : e k j ∈ U := by
      have m : ⁅e k i,⁅e k j,x⁆⁆ ∈ U := U.lie_mem (U.lie_mem hx)
      rw [isolate x ij] at m
      have g := U.smul_mem (x i)⁻¹ m
      rw [inv_smul_smul₀ hi] at g; exact g
    have all (j : Fin 3) : e k j ∈ U := by
      by_cases ij : i = j
      · subst j
        obtain ⟨l,hl⟩ := exists_ne i
        have m : ⁅e k l,⁅e k i,e k l⁆⁆ ∈ U := U.lie_mem (U.lie_mem (other l hl.symm))
        rw [isolate _ hl,show e k l l = 1 by simp [e],one_smul] at m
        exact m
      exact other j ij
    apply top_unique; intro v _
    rw [expand v]
    exact U.add_mem (U.add_mem (U.smul_mem _ (all _)) (U.smul_mem _ (all _))) (U.smul_mem _ (all _))
  · intro ab
    have g := congrFun (ab.trivial (e k 0) (e k 1)) 2
    simp [table,e] at g

attribute [local instance] simple

def model (k : Type*) [Field k] [CharP k 2] : Model k where
  V := V k

theorem dim (k : Type*) [Field k] [CharP k 2] : (model k).dim = 3 := by
  change finrank k (Fin 3 → k) = 3
  simp

/-- Witt generators in the cyclic basis. -/
theorem presentation (k : Type*) [Field k] [CharP k 2] : (model k).Witt3 := by
  change ∃ E : Module.Basis (Fin 3) k (V k), ⁅E 0,E 1⁆ = E 0 ∧ ⁅E 0,E 2⁆ = E 1 ∧ ⁅E 1,E 2⁆ = E 2
  let w : Fin 3 → V k := ![![1,1,0],![1,1,1],![1,0,1]]
  have lin : LinearIndependent k w := by
    apply Fintype.linearIndependent_iff.mpr
    intro r h i
    rw [Fin.sum_univ_three] at h
    have g (i : Fin 3) := congrFun h i
    have a := g 0
    have b := g 1
    have c := g 2
    simp [w] at a b c
    fin_cases i
    · change r 0 = 0; linear_combination a - c
    · change r 1 = 0; linear_combination b + c - a
    · change r 2 = 0; linear_combination a - b
  let E := Module.Basis.mk lin ((lin.span_eq_top_of_card_eq_finrank (by simp [V])).ge)
  refine ⟨E,?_⟩
  have Eeq (i : Fin 3) : E i = w i := by simp [E]
  rw [Eeq,Eeq,Eeq]
  have t : (1 : k) + 1 = 0 := by rw [one_add_one_eq_two]; simpa using CharP.cast_eq_zero k 2
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [w,table,t]

def op (k : Type*) [Field k] [CharP k 2] (i : Fin 2) : LieDerivation k (V k) (V k) :=
  square (ad k (V k) (e k i.castSucc))

theorem op_apply (i : Fin 2) (x : V k) (j : Fin 3) :
    op k i x j = if j = i.castSucc then 0 else x j := by
  fin_cases i <;> fin_cases j <;> simp [op,square_apply,ad_apply,table,e]

def frame (k : Type*) [Field k] [CharP k 2] : Frame k (V k) 2 where
  op := op k
  inside _ := square_mem (ad_mem _)
  independent := by
    apply Fintype.linearIndependent_iff.mpr
    intro r h i
    rw [Fin.sum_univ_two] at h
    have g (j : Fin 3) := congrFun (DFunLike.congr_fun h (e k j)) j
    fin_cases i
    · simpa [op_apply,e] using g 1
    · simpa [op_apply,e] using g 0
  commute := by intros i j x; ext l; simp only [op_apply]; split_ifs <;> rfl
  idem := by intros i x; ext l; simp only [op_apply]; split_ifs <;> rfl

def params (k : Type*) [Field k] [CharP k 2] : V k × k × k →ₗ[k] LieDerivation k (V k) (V k) where
  toFun p := ad k (V k) p.1 + (p.2.1 • op k 0 + p.2.2 • op k 1)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
  map_smul' r x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply]

theorem param_eval (p : V k × k × k) (x : V k) (i : Fin 3) :
    params k p x i = ⁅p.1,x⁆ i + (p.2.1 * op k 0 x i + p.2.2 * op k 1 x i) := by
  change (ad k (V k) p.1 x) i + _ = _
  rw [ad_apply]; rfl

theorem param_inj (k : Type*) [Field k] [CharP k 2] : Function.Injective (params k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p h
  have g (i j : Fin 3) : params k p (e k i) j = 0 := by rw [h]; rfl
  have a := g 1 2
  have b := g 2 0
  have c := g 0 1
  have d := g 1 1
  have f := g 0 0
  simp [param_eval,table,e,op_apply] at a b c d f
  refine Prod.ext (funext ?_) (Prod.ext d f)
  intro i; fin_cases i
  · exact a
  · exact b
  · exact c

theorem param_onto (k : Type*) [Field k] [CharP k 2] : Function.Surjective (params k) := by
  intro D
  let p : V k × k × k := (![D (e k 1) 2,D (e k 2) 0,D (e k 0) 1],D (e k 1) 1,D (e k 0) 0)
  have cyclic (i j l : Fin 3) (h : ⁅e k i,e k j⁆ = e k l) (r : Fin 3) :
      D (e k l) r = (⁅D (e k i),e k j⁆ + ⁅e k i,D (e k j)⁆) r := by
    rw [← h,LieDerivation.apply_lie_eq_add,add_comm]
  have a := cyclic 0 1 2 (by ext i; fin_cases i <;> simp [table,e])
  have b := cyclic 1 2 0 (by ext i; fin_cases i <;> simp [table,e])
  have c := cyclic 2 0 1 (by ext i; fin_cases i <;> simp [table,e])
  have h := a 1
  have g := b 2
  have u := c 0
  have t := a 2
  simp [table,e] at h g u t
  have eq (i : Fin 3) : params k p (e k i) = D (e k i) := by
    ext j; fin_cases i <;> fin_cases j <;> simp [param_eval,p,table,e,op_apply] <;> grind
  refine ⟨p,LieDerivation.ext fun x => ?_⟩
  rw [expand x]; simp only [map_add,map_smul,eq]

theorem env (k : Type*) [Field k] [CharP k 2] : (model k).envDim = 5 := by
  have eq : (envelope k (V k)).toSubmodule = LinearMap.range (params k) := by
    apply le_antisymm
    · rw [LinearMap.range_eq_top.mpr (param_onto k)]; exact le_top
    rintro _ ⟨p,rfl⟩
    let E := (envelope k (V k)).toSubmodule
    exact E.add_mem (ad_mem _) (E.add_mem (E.smul_mem _ ((frame k).inside 0))
      (E.smul_mem _ ((frame k).inside 1)))
  change finrank k (envelope k (V k)).toSubmodule = 5
  rw [eq,LinearMap.finrank_range_of_inj (param_inj k)]
  simp [V,finrank_prod]

theorem self (k : Type*) [Field k] [CharP k 2] : (frame k).SelfCentralizing := by
  intro D h
  obtain ⟨p,rfl⟩ := param_onto k D
  have comm (i j : Fin 2) : ⁅op k i,op k j⁆ = 0 := by
    apply LieDerivation.ext; intro x
    rw [LieDerivation.lie_apply,LieDerivation.zero_apply,sub_eq_zero]
    exact (frame k).commute i j x
  have kill (i : Fin 2) : op k i p.1 = 0 := by
    have g := h.2 i
    change ⁅op k i,ad k (V k) p.1 + (p.2.1 • op k 0 + p.2.2 • op k 1)⁆ = 0 at g
    rw [lie_add,lie_add,lie_smul,lie_smul,comm,comm,smul_zero,smul_zero,add_zero,add_zero,
      bracket_ad,← map_zero (ad k (V k))] at g
    exact simple_ad_injective g
  have e : p.1 = 0 := by
    ext i
    have g := congrFun (kill 0) i
    have f := congrFun (kill 1) i
    fin_cases i <;> simp [op_apply] at g f ⊢ <;> assumption
  let S := Submodule.span k (Set.range (frame k).op)
  have sub (i : Fin 2) : op k i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  change ad k (V k) p.1 + (p.2.1 • op k 0 + p.2.2 • op k 1) ∈ S
  rw [e,map_zero,zero_add]; exact S.add_mem (S.smul_mem _ (sub 0)) (S.smul_mem _ (sub 1))

theorem row (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] : (model k).Row2 1 0 5 := by
  have rank : (model k).rank 2 := (self k).hasRank
  refine ⟨rank,dim k,env k,?_⟩
  intro T
  exact ⟨(T.one_iff_three rank).mpr (dim k),Submodule.finrank_eq_zero.mpr
    ((T.zero_iff_three rank).mpr (dim k))⟩

end LieCharTwo.Witt
namespace LieCharTwo.Witt
open Module LinearMap
variable {k : Type*} [Field k] [CharP k 2]

variable {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [LieAlgebra.IsSimple k L]
  {T : Frame k L 2} {a b : Index 2}

omit [LieAlgebra.IsSimple k L] in
theorem proportional (h : T.Full 1) (ha : a ≠ 0) {x : L} (hx : x ∈ T.X a) (nx : x ≠ 0)
    {y : L} (hy : y ∈ T.X a) : ∃ c : k, c • x = y := by
  have sub : k ∙ x ≤ T.X a := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have dim : finrank k (T.X a) = 1 := h.2 a ha
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [dim,finrank_span_singleton nx])
  exact Submodule.mem_span_singleton.mp (eq.ge hy)

theorem mixed_ne (h : T.Full 1) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    {x y : L} (hx : x ∈ T.X a) (nx : x ≠ 0) (hy : y ∈ T.X b) (ny : y ≠ 0) : ⁅x,y⁆ ≠ 0 := by
  intro e
  apply T.rank_two_support (a+b) (Frame.Binary.sum_ne ab)
  apply bot_unique
  apply Frame.mixed_span ha hb ab
  intro u hu v hv
  obtain ⟨r,rfl⟩ := proportional h ha hx nx hu
  obtain ⟨s,rfl⟩ := proportional h hb hy ny hv
  rw [smul_lie,lie_smul,e,smul_zero,smul_zero]; exact Submodule.zero_mem _

variable [IsAlgClosed k]

theorem normalize (h : T.Full 1) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) :
    ∃ x ∈ T.X a, x ≠ 0 ∧ ∀ y ∈ T.X b, ⁅x,⁅x,y⁆⁆ = y := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (T.rank_two_support a ha)
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (T.rank_two_support b hb)
  have hz := T.bracket_mem hx hy
  have nz := mixed_ne h ha hb ab hx nx hy ny
  have n := mixed_ne h ha (Frame.Binary.sum_ne ab) (by simpa using hb) hx nx hz nz
  have g : ⁅x,⁅x,y⁆⁆ ∈ T.X b := Frame.Binary.twice a b ▸ T.bracket_mem hx hz
  obtain ⟨r,er⟩ := proportional h hb hy ny g
  have nr : r ≠ 0 := by intro e; rw [e,zero_smul] at er; exact n er.symm
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (n := 2) (by decide)
  have nu : u ≠ 0 := by intro e; simp [e] at hu; exact nr hu.symm
  refine ⟨u • x,(T.X a).smul_mem _ hx,smul_ne_zero nu nx,?_⟩
  intro v hv
  obtain ⟨s,rfl⟩ := proportional h hb hy ny hv
  rw [lie_smul,lie_smul,smul_lie,smul_lie,lie_smul,← er,smul_smul u u,← pow_two,hu,inv_smul_smul₀ nr]

theorem cyclic (h : T.Full 1) : ∃ x y z : L, x ≠ 0 ∧ ⁅x,y⁆ = z ∧ ⁅x,z⁆ = y ∧ ⁅y,z⁆ = x := by
  have ha : (![1,0] : Index 2) ≠ 0 := by decide
  have hb : (![0,1] : Index 2) ≠ 0 := by decide
  obtain ⟨x,hx,nx,g⟩ := normalize h ha hb (by decide)
  obtain ⟨y,hy,_,f⟩ := normalize h hb ha (by decide)
  exact ⟨x,y,⁅x,y⁆,nx,rfl,g y hy,by rw [swap_lie k x y,f x hx]⟩

attribute [local instance] ring alg simple

omit [IsAlgClosed k] [FiniteDimensional k L] [LieAlgebra.IsSimple k L] in
theorem hom {x y z : L} (xy : ⁅x,y⁆ = z) (xz : ⁅x,z⁆ = y) (yz : ⁅y,z⁆ = x) :
    ∃ f : V k →ₗ⁅k⁆ L, f (e k 0) = x := by
  let f : V k →ₗ[k] L := ((LinearMap.proj 0).smulRight x + (LinearMap.proj 1).smulRight y) +
    (LinearMap.proj 2).smulRight z
  have apply (u : V k) : f u = u 0 • x + u 1 • y + u 2 • z := rfl
  have lie (u v : V k) : f ⁅u,v⁆ = ⁅f u,f v⁆ := by
    rw [apply,apply,apply,table]
    simp [add_lie,lie_add,
      smul_lie,lie_smul,lie_self,xy,xz,yz,swap_lie k y x,swap_lie k z x,swap_lie k z y,
      add_smul,smul_add,smul_smul,mul_comm]
    abel
  refine ⟨⟨f,fun {_ _} => lie _ _⟩,?_⟩
  change f (e k 0) = x; simp [apply,e]

theorem unique (rank : HasRank k L 2) (h : T.Full 1) : Nonempty (L ≃ₗ⁅k⁆ V k) := by
  obtain ⟨x,y,z,nx,xy,xz,yz⟩ := cyclic h
  obtain ⟨f,hf⟩ := hom (k := k) xy xz yz
  have inj : Function.Injective f := by
    apply (LieHom.ker_eq_bot f).mp
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top f.ker with e | e
    · exact e
    · have m : Witt.e k 0 ∈ f.ker := by rw [e]; trivial
      exact (nx (hf.symm.trans (LieHom.mem_ker.mp m))).elim
  have sur : Function.Surjective f.toLinearMap := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,LinearMap.finrank_range_of_inj (show Function.Injective f.toLinearMap from inj),
      (T.one_iff_three rank).mp h]
    simp [V]
  exact ⟨(LieEquiv.ofBijective f ⟨inj,sur⟩).symm⟩

/-- The first row of Note 26 in both directions. -/
theorem first_row (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] :
    ∃ A : Model k, A.Witt3 ∧ A.Row2 1 0 5 ∧ ∀ B : Model k, B.rank 2 → B.dim = 3 → B.Iso A := by
  refine ⟨model k,presentation k,row k,?_⟩
  intro B h d
  obtain ⟨S⟩ := h.1
  exact unique h ((S.one_iff_three h).mpr d)

end LieCharTwo.Witt
