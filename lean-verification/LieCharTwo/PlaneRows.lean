import LieCharTwo.PlaneModel
import LieCharTwo.PlaneQuotient

namespace LieCharTwo.PlaneRows

open Module FanoDirections PencilLabels PencilTwist PencilSwitch PencilTable SpecialSizes SpecialIdeal PlaneSection PlaneQuotient

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} (G : Grading W) {i j l : I} {t : L}

variable {Q : Type*} [LieRing Q] [LieAlgebra k Q] (f : L →ₗ[k] Q)
  (s : DirectSum.IsInternal W) (h : finrank k (W 0) = 3) (p : Axis G i j l t) (m : Image t f)

def Row (f : L →ₗ[k] Q) (j l : I) :=
  (∃ x : W j, f x ≠ 0) ∧ ∀ x : W j, f x = 0 ↔ x ∈ LinearMap.ker (form W G.χ j l)

omit [FiniteDimensional k L] [CharP k 2] in
theorem weight (ht : t ∈ W 0) (a : G.χ j t = 0) {x : L} (hx : x ∈ W j) : x ∈ central k t :=
  SpecialSizes.mem.mpr (by rw [G.act _ ht _ _ hx,a])

omit [FiniteDimensional k L] in
include p m in
theorem diagonal {x y : L} (hx : x ∈ W 0) (hy : y ∈ W 0)
    (a : G.χ j x = G.χ j y) (b : G.χ l x = G.χ l y) : f x = f y := by
  let r := G.χ i x - G.χ i y
  have e : x = y + r • t := by
    apply CentralLocal.sep G p.free hx ((W 0).add_mem hy ((W 0).smul_mem _ p.tor))
    · simp [r,p.one]
    · simp [p.a,a]
    · simp [p.b,b]
  rw [e,map_add,map_smul,m.kill,smul_zero,add_zero]

omit [FiniteDimensional k L] [CharP k 2] in
include m in
theorem act {H : L} (ht : t ∈ W 0) (z : G.χ 0 t = 0) (a : G.χ j t = 0) (hH : H ∈ W 0)
    (x : Q) (hx : x ∈ (W j).map f) : ⁅f H,x⁆ = G.χ j H • x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [← m.lie _ (weight G ht z hH) _ (weight G ht a hy),G.act _ hH _ _ hy,map_smul]

omit [FiniteDimensional k L] [CharP k 2] in
theorem nonzero (r : Row G f j l) : ∃ x ∈ (W j).map f, x ≠ 0 := by
  obtain ⟨x,hx⟩ := r.1
  exact ⟨f x,⟨x,x.property,rfl⟩,hx⟩

omit [FiniteDimensional k L] [CharP k 2] in
include m in
theorem dual (ht : t ∈ W 0) (a : G.χ j t = 0) (r : Row G f j l)
    (x : Q) (hx : x ∈ (W j).map f) (nx : x ≠ 0) :
    ∃ w : Q, ∃ D ∈ W 0, G.χ j D = 0 ∧ G.χ l D = 1 ∧ ⁅w,x⁆ = f D := by
  obtain ⟨u,hu,rfl⟩ := hx
  let v : W j := ⟨u,hu⟩
  have ex : ∃ y : W j, G.χ l ⁅u,(y : L)⁆ ≠ 0 := by
    by_contra! e
    apply nx ((r.2 v).mpr _)
    apply LinearMap.mem_ker.mpr
    ext y
    exact e y
  obtain ⟨y,e⟩ := ex
  let c := (G.χ l ⁅u,(y : L)⁆)⁻¹
  refine ⟨-(c • f y),c • ⁅u,(y : L)⁆,(W 0).smul_mem _ (same G hu y.property),?_,?_,?_⟩
  · rw [map_smul,diag G hu y.property,smul_zero]
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ e]
  rw [neg_lie,lie_skew,lie_smul,map_smul,m.lie _ (weight G ht a hu) _ (weight G ht a y.property)]

set_option maxHeartbeats 600000 in
include s h p m in
theorem plane (x : Row G f j l) (y : Row G f l j) (z : Row G f (j+l) j) : Nonempty (PlaneModel.Plane k Q) := by
  obtain ⟨H,u,_,a,b⟩ := coords G h p.free 0 0 1
  obtain ⟨K,v,_,c,d⟩ := coords G h p.free 0 1 0
  have e := (PlaneSection.binary G p).2.2.1
  have r : G.χ (j+l) t = 0 := by rw [G.add _ p.tor,p.a,p.b,zero_add]
  have t0 (x : L) (hx : x ∈ W 0) : G.χ 0 x = 0 := by
    have g := G.add _ hx 0 0
    rwa [zero_add,PencilElimination.twice (k := k)] at g
  refine ⟨⟨f H,f K,(W j).map f,(W l).map f,(W (j+l)).map f,?_,?_,?_,?_,?_,?_,?_,
    nonzero G f x,nonzero G f y,nonzero G f z,?_,?_,?_,?_,PlaneQuotient.squares G f m⟩⟩
  · intro w hw; rw [act G f m p.tor e p.a u w hw,a,zero_smul]
  · intro w hw; rw [act G f m p.tor e p.a v w hw,c,one_smul]
  · intro w hw; rw [act G f m p.tor e p.b u w hw,b,one_smul]
  · intro w hw; rw [act G f m p.tor e p.b v w hw,d,zero_smul]
  · intro w hw; rw [act G f m p.tor e r u w hw,G.add _ u,a,b,zero_add,one_smul]
  · intro w hw; rw [act G f m p.tor e r v w hw,G.add _ v,c,d,add_zero,one_smul]
  · rw [← m.lie _ (weight G p.tor e u) _ (weight G p.tor e v),G.act _ u _ _ v,t0 H u,zero_smul,map_zero]
  · intro w hw nw
    obtain ⟨q,D,hD,A,B,E⟩ := dual G f m p.tor p.a x w hw nw
    exact ⟨q,E.trans (diagonal G f p m hD u (A.trans a.symm) (B.trans b.symm))⟩
  · intro w hw nw
    obtain ⟨q,D,hD,A,B,E⟩ := dual G f m p.tor p.b y w hw nw
    exact ⟨q,E.trans (diagonal G f p m hD v (B.trans c.symm) (A.trans d.symm))⟩
  · intro w hw nw
    obtain ⟨q,D,hD,A,B,E⟩ := dual G f m p.tor r z w hw nw
    rw [G.add _ hD,B] at A
    have C : G.χ l D = 1 := add_left_cancel (A.trans (PencilElimination.twice (k := k) 1).symm)
    refine ⟨q,?_⟩
    rw [E,← map_add]
    exact diagonal G f p m hD ((W 0).add_mem u v) (by rw [map_add,a,c,zero_add,B]) (by rw [map_add,b,d,add_zero,C])
  intro w
  obtain ⟨q,hq,rfl⟩ := m.onto w
  obtain ⟨q1,hq1,z,hz,rfl⟩ := Submodule.mem_sup.mp (PlaneSection.cover G s p hq)
  obtain ⟨q2,hq2,y,hy,rfl⟩ := Submodule.mem_sup.mp hq1
  obtain ⟨D,hD,x,hx,rfl⟩ := Submodule.mem_sup.mp hq2
  refine ⟨G.χ l D,G.χ j D,f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,f z,⟨z,hz,rfl⟩,?_⟩
  have eq := diagonal G f p m hD ((W 0).add_mem ((W 0).smul_mem (G.χ l D) u) ((W 0).smul_mem (G.χ j D) v))
    (by simp [a,c]) (by simp [b,d])
  rw [map_add,map_add,map_add,eq,map_add,map_smul,map_smul]

end LieCharTwo.PlaneRows
