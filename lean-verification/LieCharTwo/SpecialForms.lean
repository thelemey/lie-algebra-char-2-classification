import LieCharTwo.SpecialSizes
import LieCharTwo.SpecialRanks

namespace LieCharTwo.SpecialForms

open Module FanoDirections PencilTable PencilSwitch PencilTwist PencilPropagation PencilElimination SpecialTorus

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I}

structure Data (G : Grading W) (i : I) (N : ∀ j, End k (W j)) (d : I → I → k) (t : L) : Prop where
  chart : Chart G i N d
  torus : Torus G i N t
  nd : ∀ j, Pair i j → (form W G.χ i j).Nondegenerate
  nil : ∀ j, ∀ x, N j (N j x) = 0
  pencil : ∀ j l, PencilLabels.Free i j l → ∃ c : k, c ≠ 0 ∧ ∀ x y,
    form W G.χ j l x y = d j l * form W G.χ j i x y + c * form W G.χ j i (N j x) y
  test : ∀ j l, PencilLabels.Free i j l → ∀ x : W j, N j x = 0 →
    G.χ l (G.sqr x) = (d j l)^2 * G.χ i (G.sqr x)

variable {N : ∀ j, End k (W j)} {d : I → I → k} {t : L} (p : Data G i N d t)

omit [FiniteDimensional k L] [CharP k 2] in
include p in
theorem even (nj : j ≠ 0) (hj : G.χ j t = 0) : Pair i j ∧ finrank k (LinearMap.range (N j)) = 2 := by
  have ij : Pair i j := ⟨p.chart.hi,nj,fun e => zero_ne_one (hj.symm.trans (e ▸ p.torus.2.1))⟩
  refine ⟨ij,?_⟩
  rcases p.torus.2.2.2 j ij with a|a
  · exact a.2
  exact (zero_ne_one (hj.symm.trans a.1)).elim

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem vanish (g : PencilLabels.Free i j l) : d j l = 0 ↔ G.χ j t = 0 ∧ G.χ l t = 0 := by
  have ij : Pair i j := ⟨g.1,g.2.1,g.2.2.2.1⟩
  have il : Pair i l := ⟨g.1,g.2.2.1,g.2.2.2.2.2.1⟩
  constructor
  · intro h
    have a := (bit G p.chart g).mpr (.inl h)
    have b := (classify G p.chart g a).mpr h
    have x := p.torus.2.2.2 j ij
    have y := p.torus.2.2.2 l il
    dsimp only at a b
    grind
  rintro ⟨a,b⟩
  exact (classify G p.chart g (even G p ij.2.1 a).2).mp (even G p il.2.1 b).2

include p in
theorem row (nj : j ≠ 0) (hj : G.χ j t = 0) (x : W j) (hx : N j x = 0) :
    (∀ y : W j, ⁅(x : L),(y : L)⁆ = form W G.χ j i x y • t) ∧ G.sqr x = G.χ i (G.sqr x) • t := by
  obtain ⟨ij,r⟩ := even G p nj hj
  obtain ⟨l,g⟩ := basis _ _ ij
  have c := SpecialTorus.coord G p.chart p.torus g r
  obtain ⟨ht,a,z,_⟩ := p.torus
  constructor
  · intro y
    apply CentralLocal.sep G g (same G x.property y.property) ((W 0).smul_mem _ ht)
    · rw [map_smul,a,smul_eq_mul,mul_one]; rfl
    · rw [map_smul,hj,smul_zero,diag G x.property y.property]
    rw [map_smul,c,smul_eq_mul,mul_comm]
    exact p.chart.row j l g x hx y
  apply CentralLocal.sep G g (G.tor _ _ x.property) ((W 0).smul_mem _ ht)
  · rw [map_smul,a,smul_eq_mul,mul_one]
  · rw [map_smul,hj,smul_zero]; exact self G x.property
  have e := tor_square G ht g.2.2.1
  rw [z,c] at e
  rw [map_smul,c,smul_eq_mul,mul_comm,p.test j l g x hx,← e]

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem free (jl : Pair j l) (a : G.χ j t = 0) (b : G.χ l t = 0) : PencilLabels.Free i j l := by
  have ij := (even G p jl.1 a).1
  have il := (even G p jl.2.1 b).1
  refine ⟨ij.1,jl.1,jl.2.1,ij.2.2,jl.2.2,il.2.2,?_⟩
  intro e
  have u := G.add _ p.torus.1 i j
  rw [e,b,a,p.torus.2.1,add_zero] at u
  exact zero_ne_one u

omit [CharP k 2] [FiniteDimensional k L] in
include p in
theorem radical (jl : Pair j l) (a : G.χ j t = 0) (b : G.χ l t = 0) :
    LinearMap.ker (form W G.χ j l) = LinearMap.ker (N j) := by
  have g := free G p jl a b
  obtain ⟨c,nc,f⟩ := p.pencil j l g
  have z := (vanish G p g).mpr ⟨a,b⟩
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply (p.chart.nd j (even G p jl.1 a).1).1
    intro y
    have e := f x y
    rw [h,LinearMap.zero_apply,z,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_left nc
  intro h
  apply LinearMap.ext
  intro y
  rw [f,h,z,map_zero,LinearMap.zero_apply,zero_mul,mul_zero,zero_add]

omit [CharP k 2] in
include p in
theorem ranks (jl : Pair j l) (a : G.χ j t = 0) (b : G.χ l t = 0) :
    finrank k (LinearMap.range (form W G.χ j l)) = 2 ∧ finrank k (LinearMap.ker (N j)) = 6 := by
  have u := (form W G.χ j l).finrank_range_add_finrank_ker
  have v := (N j).finrank_range_add_finrank_ker
  rw [radical G p jl a b,G.dim j jl.1] at u
  rw [(even G p jl.1 a).2,G.dim j jl.1] at v
  omega

omit [FiniteDimensional k L] in
include p in
theorem regular (jl : Pair j l) (ne : ¬ (G.χ j t = 0 ∧ G.χ l t = 0)) : (form W G.χ j l).Nondegenerate := by
  by_cases a : i = j
  · subst j; exact p.nd l jl
  by_cases b : i = l
  · subst l; exact p.chart.nd j (PencilTwist.flip jl)
  have ij : Pair i j := ⟨p.chart.hi,jl.1,a⟩
  have nd := p.chart.nd j ij
  by_cases e : i+j = l
  · subst l
    rw [add_comm]
    have eq : form W G.χ j (j+i) = form W G.χ j i := LinearMap.ext fun x => LinearMap.ext fun y => SpecialRanks.along G x y
    rwa [eq]
  have g : PencilLabels.Free i j l := ⟨p.chart.hi,jl.1,jl.2.1,a,jl.2.2,b,e⟩
  have nz := mt (vanish G p g).mp ne
  obtain ⟨c,_,f⟩ := p.pencil j l g
  have left (x : W j) (h : ∀ y, form W G.χ j l x y = 0) : x = 0 := by
    have z : d j l • x + c • N j x = 0 := by
      apply nd.1
      intro y
      rw [map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
        smul_eq_mul,smul_eq_mul,← f,h]
    have q := congrArg (N j) z
    rw [map_add,map_smul,map_smul,p.nil,smul_zero,add_zero,map_zero] at q
    rw [(smul_eq_zero.mp q).resolve_left nz,smul_zero,add_zero] at z
    exact (smul_eq_zero.mp z).resolve_left nz
  refine ⟨left,fun x h => left x fun y => ?_⟩
  change G.χ l ⁅(x : L),(y : L)⁆ = 0
  rw [← lie_skew,map_neg,PencilTable.minus]
  exact h y

include p in
theorem mixed (jl : Pair j l) (a : G.χ j t = 0) (b : G.χ l t = 0)
    (x : W j) (hx : N j x = 0) (y : W l) :
    N (j+l) (SpecialRanks.mul G rfl x y) = 0 := by
  have z : G.χ (j+l) t = 0 := by rw [G.add _ p.torus.1,a,b,zero_add]
  have u := line jl (rfl : j+l = j+l)
  apply LinearMap.mem_ker.mp
  rw [← radical G p (PencilTwist.flip u.1) z b,LinearMap.mem_ker]
  apply LinearMap.ext
  intro w
  have e : ⁅(y : L),(w : L)⁆ ∈ W j := by
    have v := G.close _ _ _ y.property _ w.property
    rwa [u.2.2.1] at v
  have f : ⁅(x : L),(w : L)⁆ ∈ W l := by
    have v := G.close _ _ _ x.property _ w.property
    rwa [u.2.2.2.2] at v
  have d := congrArg (G.χ l) (leibniz_lie (x : L) (y : L) (w : L))
  have r : ⁅(x : L),⁅(y : L),(w : L)⁆⁆ = _ := (row G p jl.1 a x hx).1 ⟨_,e⟩
  rw [map_add,diag G y.property f,add_zero,r,map_smul,b,smul_zero] at d
  exact d.symm

end LieCharTwo.SpecialForms
