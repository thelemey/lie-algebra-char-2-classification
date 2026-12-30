import LieCharTwo.FilteredLayers
import LieCharTwo.FourGauge
import LieCharTwo.FourValues

namespace LieCharTwo.FourExact

set_option maxHeartbeats 1800000

open Module LinearMap FanoDirections PencilTable PencilSwitch PencilTwist SpecialForms SpecialRanks OddNeighbors SpecialSizes WeightBlocks OddLayers OddGlobal OddProducts OddRelations OddMoves OddTransport OddAtlas OddShifts OddMatrices GradedPair GradedForm OddFiltration FilteredOrder FilteredTorus Corrections RelativeMaps FourShift FourValues FilteredLift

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

local notation "A" => (LieAlgebra.ad k L : C2 k L)
local notation "P" => flag (laws G p)

variable {C : C2 k L} (c : FourCycle.Closed (laws G p) (W 0) C)
  (gen : product O O = S)

include h q in
theorem onOdd (f : End k L) (m : ∀ x ∈ M₁, f x = 0)
    (n : ∀ a, G.χ a t = 1 → ∀ u, f (V G p q a u) = 0) : ∀ x ∈ O, f x = 0 := by
  suffices O ≤ ker f from fun x hx => mem_ker.mp (this hx)
  rw [(identify G p.internal p.data.torus).2.1,SpecialSizes.piece]
  apply iSup_le
  intro a x hx
  have v := OddLayers.val G p a.property
  obtain ⟨u,g,_⟩ := OddShifts.coordinates G p h q v hx
  have e := m _ g
  rw [map_sub,n _ v u,sub_zero] at e
  exact mem_ker.mpr e

include h q in
theorem onEven (f : End k L) (m : ∀ x ∈ Y₀, f x = 0)
    (n : ∀ j, f (low G p q j) = 0) : ∀ x ∈ S, f x = 0 := by
  suffices S ≤ ker f from fun x hx => mem_ker.mp (this hx)
  rw [(identify G p.internal p.data.torus).1,SpecialSizes.piece]
  apply iSup_le
  rintro ⟨a,ha⟩ x hx
  change x ∈ W a at hx
  by_cases z : a = 0
  · subst a; exact mem_ker.mpr (m x (FourShift.tor G p hx))
  let j : J G t := ⟨a,z,ha⟩
  obtain ⟨b,e⟩ := GradedPair.axis G p q j hx
  have l : low G p q j ∈ W j.val := (W j.val).smul_mem _ (X j).property
  have g : x - b • low G p q j ∈ Y₀ := by
    apply (GradedForm.testY G p q j ((W j.val).sub_mem hx ((W j.val).smul_mem _ l))).mpr
    rw [lie_sub,lie_smul,e,OddShifts.dual G p h q j,sub_self]
  have d := m _ g
  rw [map_sub,map_smul,n,smul_zero,sub_zero] at d
  exact mem_ker.mpr d

set_option maxHeartbeats 600000 in
include c h q in
theorem remove : ∃ f : End k L, (∀ x, f x ∈ U₂) ∧ (∀ x ∈ Y₀ ⊔ O, f x = 0) ∧
    ∀ x ∈ O, ∀ y ∈ O, f ⁅x,y⁆ = C x y := by
  have hi := p.data.torus.2.1
  let : Nontrivial E := finrank_pos_iff.mp (by rw [p.rank]; decide)
  obtain ⟨w,nw⟩ := exists_ne (0 : E)
  obtain ⟨f,im,kill,e⟩ := FourCycle.choose _ c _ (oddV G p q hi w)
    (fun _ hx => FourShift.faithful G p q hx hi nw)
  have fy (x : L) (hx : x ∈ Y₀) := kill x (Submodule.mem_sup_left hx)
  have pair (a b : I) (ha : G.χ a t = 1) (hb : G.χ b t = 1) (u v : E) :
      f ⁅V G p q a u,V G p q b v⁆ = C (V G p q a u) (V G p q b v) := by
    by_cases z : a = b
    · subst b
      have g := FourShift.tor G p (PencilSwitch.same G (vwt G p q ha u) (vwt G p q ha v))
      rw [fy _ g,FourValues.vanish G p h q ha c ha _ _ g]
    obtain ⟨j,rfl⟩ := FourValues.index G p ha hb z
    obtain ⟨s,r,d,m,n⟩ := FourPair.pair _ (GradedForm.dual G p h q j) p.rank (GradedForm.sym G p q j) w nw
    have t := e _ (low_mem G p q j) _ (FourCycle.top _ c (oddV G p q ha s) (oddV G p q hb r))
      (low_value G p h q j ha c hi d m n)
    have g := fy _ (GradedForm.negative G p h q j ha u v)
    rw [map_sub,map_smul,sub_eq_zero] at g
    rw [g,t,FourValues.factor G p h q j ha c hb d]
  let H : C2 k L := (A : C2 k L).compr₂ f - C
  have m (x : L) (hx : x ∈ M₁) (y : L) (hy : y ∈ O) : H x y = 0 := by
    change f ⁅x,y⁆ - C x y = 0
    rw [fy _ (OddProducts.mo G p x hx y hy),FourCycle.vanish _ c (Submodule.mem_sup_right hx) hy,sub_zero]
  have a : ∀ x, H x x = 0 := by
    intro x; change f ⁅x,x⁆ - C x x = 0
    rw [lie_self,map_zero,c.rel.1,sub_zero]
  refine ⟨f,im,kill,fun x hx y hy => sub_eq_zero.mp (show H x y = 0 from ?_)⟩
  apply onOdd G p h q (H.flip y) (fun u hu => m u hu y hy) _ x hx
  intro b hb v
  change H (V G p q b v) y = 0
  apply onOdd G p h q (H (V G p q b v)) _ _ y hy
  · intro u hu
    rw [skew H a u,m u hu _ (oddV G p q hb v),neg_zero]
  intro l hl z
  exact sub_eq_zero.mpr (pair b l hb hl v z)

include c h q in
theorem finish (zero : ∀ x ∈ O, ∀ y ∈ O, C x y = 0) :
    ∀ x, ∀ y ∈ O, C x y = 0 := by
  have all (j : J G t) (y : L) (hy : y ∈ O) : C (low G p q j) y = 0 := by
    apply onOdd G p h q (C (low G p q j)) (fun _ hm => FourCycle.right _ c _ hm) _ y hy
    intro a ha w
    by_cases nw : w = 0
    · simp [nw]
    obtain ⟨u,v,d,m,n⟩ := FourPair.pair _ (GradedForm.dual G p h q j) p.rank (GradedForm.sym G p q j) w nw
    have hi := p.data.torus.2.1
    have b := OddNeighbors.odd G p.data j.property.2 hi rfl
    have e := low_value G p h q j hi c ha d m n
    rwa [zero _ (oddV G p q hi u) _ (oddV G p q b v),zero_lie,add_zero] at e
  intro x y hy
  have hx : x ∈ S ⊔ O := by rw [(laws G p).co.sup_eq_top]; trivial
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have g : C u y = 0 := onEven G p h q (C.flip y)
    (fun _ he => FourCycle.vanish _ c (Submodule.mem_sup_left he) hy) (fun j => all j y hy) u hu
  rw [map_add,LinearMap.add_apply,g,zero v hv y hy,add_zero]

include gen h q in
theorem exact_at : ExactAt P A (unary (W 0) A) (binary (W 0) A) 4 := by
  intro C hc o d
  have c : FourCycle.Closed (laws G p) (W 0) C := ⟨hc,o,d⟩
  have g : FourGauge.Generated S O := by
    intro Q w
    rw [← gen]
    exact OddProducts.span.mpr w
  obtain ⟨f,im,kill,e⟩ := remove G p h q c
  have r := FourGauge.relative _ c g kill (FourShift.tor G p) e
  have a := FourGauge.order (laws G p) im kill
  refine ⟨f,r,a,?_⟩
  have c' := FourGauge.correct _ c (FilteredLayers.order G p) r a
  apply FourGauge.raise _ c' g
  apply finish G p h q c'
  intro x hx y hy
  change C x y + (⁅f x,y⁆ + ⁅x,f y⁆ - f ⁅x,y⁆) = 0
  rw [kill _ (Submodule.mem_sup_right hx),kill _ (Submodule.mem_sup_right hy),zero_lie,lie_zero,e x hx y hy]
  abel

include gen in
theorem four [IsAlgClosed k] : ExactAt P A (unary (W 0) A) (binary (W 0) A) 4 := by
  obtain ⟨X,h⟩ := OddMoves.dual G p
  obtain ⟨q⟩ := OddAtlas.exists_atlas G p h
  exact exact_at G p h q gen

include gen in
theorem comparison [IsAlgClosed k] {B : C2 k L} (b : Law (W 0) A B) (e : two P 1 (B-A))
    (match2 : ∃ f ∈ unary (W 0) A, one P 2 f ∧ two P 3 (B-A + d1 A f)) :
    ∃ U : L ≃ₗ[k] L, (∀ t ∈ W 0, U t = t) ∧ ∀ x y, U ⁅x,y⁆ = B (U x) (U y) :=
  FilteredLayers.comparison G p b e (four G p gen) match2

end LieCharTwo.FourExact
