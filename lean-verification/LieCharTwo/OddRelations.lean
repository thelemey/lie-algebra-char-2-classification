import LieCharTwo.OddProducts

namespace LieCharTwo.OddRelations

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j a b : I} {t : L}
  {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}

variable (p : Layers G i N d t r) {x y : L}


local notation "O" => eig t (1 : k)
local notation "S" => eig t (0 : k)
local notation "M₁" => M G N t
local notation "Y₀" => Y G i t r
local notation "U₂" => U G t r

omit [CharP k 2] [FiniteDimensional k L] in
theorem grade {a b c : k} (h : a+b = c) : Rel (eig t a) (eig t b) (eig t c) := by
  intro x hx y hy
  apply SpecialSizes.mem.mpr
  rw [leibniz_lie,SpecialSizes.mem.mp hx,SpecialSizes.mem.mp hy,smul_lie,lie_smul,← add_smul,h]

omit [CharP k 2] [FiniteDimensional k L] in
theorem ss : Rel S S S := grade (zero_add _)

omit [CharP k 2] [FiniteDimensional k L] in
theorem so : Rel S O O := grade (zero_add _)

omit [FiniteDimensional k L] in
theorem oo : Rel O O S := grade (PencilElimination.twice (k := k) 1)

include p in
theorem yy : Rel Y₀ Y₀ Y₀ := by
  intro x hx y hy
  have t := (OddLayers.sub G p).2.1
  apply (stab G p (ss x (t hx) y (t hy))).mpr
  intro v hv
  rw [lie_lie]
  exact Submodule.sub_mem _ (ym G p _ hx _ (ym G p _ hy _ hv)) (ym G p _ hy _ (ym G p _ hx _ hv))

include p in
theorem yu : Rel Y₀ U₂ U₂ := by
  intro x hx y hy
  obtain ⟨a,b,_⟩ := OddLayers.sub G p
  apply (kernel G p (ss x (b hx) y (b (a hy)))).mpr
  intro v hv
  have g := (kernel G p (b (a hy))).mp hy
  rw [lie_lie,g _ hv,g _ (ym G p x hx v hv),lie_zero,sub_zero]

include p in
theorem us : Rel U₂ S Y₀ := by
  intro x hx y hy
  obtain ⟨a,b,c⟩ := OddLayers.sub G p
  apply (stab G p (ss x (b (a hx)) y hy)).mpr
  intro v hv
  rw [lie_lie,(kernel G p (b (a hx))).mp hx _ hv,lie_zero,sub_zero]
  exact uo G p _ hx _ (so _ hy _ (c hv))

include p in
theorem uu : Rel U₂ U₂ ⊥ := by
  intro x hx y hy
  obtain ⟨a,b,_⟩ := OddLayers.sub G p
  apply (show ⁅x,y⁆ = 0 → ⁅x,y⁆ ∈ (⊥ : Submodule k L) from id)
  apply exact_action G p (ss x (b (a hx)) y (b (a hy)))
  intro v hv
  rw [lie_lie,(kernel G p (b (a hx))).mp hx _ (uo G p y hy v hv),
    (kernel G p (b (a hy))).mp hy _ (uo G p x hx v hv),sub_zero]

omit [CharP k 2] in
include p in
theorem weight (hj : G.χ j t = 0) (nj : j ≠ 0) : W j ≤ product O O := by
  have d := G.dim i p.data.chart.hi
  let : Nontrivial (W i) := finrank_pos_iff.mp (by omega : 0 < finrank k (W i))
  obtain ⟨v,nv⟩ := exists_ne (0 : W i)
  obtain ⟨w,hw⟩ := CentralWitness.dual _ (p.data.nd j (even G p.data nj hj).1) v nv
  have h (z : W i) : (z : L) ∈ O := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ z.property,p.data.torus.2.1])
  intro x hx
  have x0 : x ∈ S := SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ hx,hj])
  have t (z : W i) : ⁅(z : L),x⁆ ∈ O := grade (add_zero (1 : k)) _ (h z) x x0
  have g : ⁅⁅(v : L),(w : L)⁆,x⁆ = x := by
    rw [G.act _ (PencilSwitch.same G v.property w.property) _ _ hx,show G.χ j ⁅(v : L),(w : L)⁆ = 1 from hw,one_smul]
  have a : Rel O O (product O O) := OddProducts.span.mp le_rfl
  rw [← g,lie_lie]
  exact Submodule.sub_mem _ (a _ (h v) _ (t w)) (a _ (h w) _ (t v))

omit [FiniteDimensional k L] [CharP k 2] in
theorem ideal : Rel S (product O O) (product O O) := by
  intro x hx y hy
  have a : Rel O O (product O O) := OddProducts.span.mp le_rfl
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    rw [leibniz_lie]
    exact Submodule.add_mem _ (a _ (so x hx u hu) v hv) (a u hu _ (so x hx v hv))
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add z w _ _ f g => rw [lie_add]; exact Submodule.add_mem _ f g
  | smul a z _ f => rw [lie_smul]; exact Submodule.smul_mem _ _ f

include p in
theorem derived : Rel S S (product O O) := by
  rw [(identify G p.internal p.data.torus).1,← WeightBlocks.full]
  apply on_blocks (W := W)
  intro j hj v _ a ha w _
  by_cases z : a = 0
  · subst a
    rw [← lie_skew,G.act _ w.property _ _ v.property]
    by_cases g : j = 0
    · subst j
      have e := G.add _ w.property 0 0
      rw [zero_add,PencilElimination.twice (k := k)] at e
      rw [e,zero_smul,neg_zero]; exact Submodule.zero_mem _
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (weight G p hj g v.property))
  exact ideal _ (SpecialSizes.mem.mpr (by rw [G.act _ p.data.torus.1 _ _ v.property,hj])) _ (weight G p ha z w.property)

omit [CharP k 2] in
theorem perfect (h : Regular G) (s : DirectSum.IsInternal W)
    (gen : W 0 ≤ Submodule.span k {z : L | ∃ (r : I) (x y : W r), ⁅(x : L),(y : L)⁆ = z}) :
    product (⊤ : Submodule k L) ⊤ = ⊤ := by
  apply top_unique
  conv_lhs => rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mp s).2]
  apply iSup_le
  intro j
  by_cases z : j = 0
  · subst j
    apply gen.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨r,x,y,rfl⟩
    exact Submodule.subset_span ⟨x,trivial,y,trivial,rfl⟩
  obtain ⟨l,jl⟩ := PencilLocal.other _ z
  have d := G.dim _ jl.2.1
  let : Nontrivial (W l) := finrank_pos_iff.mp (by omega : 0 < finrank k (W l))
  obtain ⟨v,nv⟩ := exists_ne (0 : W l)
  obtain ⟨w,hw⟩ := CentralWitness.dual _ (h _ _ (PencilTwist.flip jl)) v nv
  intro u hu
  have e : ⁅⁅(v : L),(w : L)⁆,u⁆ = u := by
    rw [G.act _ (PencilSwitch.same G v.property w.property) _ _ hu,show G.χ j ⁅(v : L),(w : L)⁆ = 1 from hw,one_smul]
  exact Submodule.subset_span ⟨_,trivial,_,trivial,e⟩

include p in
theorem odd_square (h : product (⊤ : Submodule k L) ⊤ = ⊤) : product O O = S := by
  have co := (identify G p.internal p.data.torus).2.2
  have b : product O O ≤ S := OddProducts.span.mpr oo
  have a : Rel O O (product O O) := OddProducts.span.mp le_rfl
  have m : product (⊤ : Submodule k L) ⊤ ≤ product O O ⊔ O := by
    apply OddProducts.span.mpr
    rw [← co.sup_eq_top]
    intro x hx y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_lie,lie_add,lie_add,show ⁅u,w⁆ + ⁅u,z⁆ + (⁅v,w⁆ + ⁅v,z⁆) = ⁅u,w⁆ + ⁅v,z⁆ + (⁅u,z⁆ + ⁅v,w⁆) by abel]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (derived G p u hu w hw))
      (Submodule.mem_sup_left (a v hv z hz))) (Submodule.mem_sup_right (Submodule.add_mem _
        (so u hu z hz) (grade (add_zero (1 : k)) v hv w hw)))
  rw [h] at m
  apply le_antisymm b
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (m (show x ∈ (⊤ : Submodule k L) from trivial))
  have z : v = 0 := (Submodule.disjoint_def.mp co.disjoint) v (by simpa using (S).sub_mem hx (b hu)) hv
  rwa [z,add_zero]

end LieCharTwo.OddRelations
