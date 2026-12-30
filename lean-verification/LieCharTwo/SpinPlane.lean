import Mathlib

namespace LieCharTwo.SpinPlane

open Module LinearMap
open scoped Classical

variable {k X Y Z : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

theorem bound [FiniteDimensional k Y] (D : End k Y) (dim : finrank k Y = 8)
    (rank : finrank k (range D) = 4) (y : Y) (ny : y ≠ 0) (v : Fin 6 → Y) (f : Fin 6 → End k Y)
    (small : ∀ i, D (v i) ∈ k ∙ y) (dual : ∀ i j, f i (v j) = if i = j then y else 0) : False := by
  let S := (k ∙ y).comap D
  let w : Fin 6 → S := fun i => ⟨v i,small i⟩
  have li : LinearIndependent k w := by
    apply LinearIndependent.of_comp S.subtype
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    change ∑ j, g j • v j = 0 at hg
    have e := congrArg (f i) hg
    simp [map_sum,dual] at e
    exact e.resolve_right ny
  let A := D.domRestrict S
  have t : range A ≤ k ∙ y := by rintro _ ⟨x,rfl⟩; exact x.property
  let B : ker A →ₗ[k] ker D := (S.subtype.comp (ker A).subtype).codRestrict (ker D)
    (fun x => mem_ker.mpr (mem_ker.mp x.property))
  have inj : Function.Injective B := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : ker D => x.val) h))
  have a := finrank_le_finrank_of_injective inj
  have b := Submodule.finrank_mono t
  rw [finrank_span_singleton ny] at b
  have c := D.finrank_range_add_finrank_ker
  have d := A.finrank_range_add_finrank_ker
  have e := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at e
  omega

def first : Fin 6 → Fin 4 := ![0,0,0,1,1,2]

def second : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

theorem indices : ∀ i j, (first i = first j ∧ second i = second j ↔ i = j) ∧
    ¬(first i = second j ∧ second i = first j) := by decide

/-- The two half-actions and their infinitesimal symmetries. -/
structure Plane (N : End k X) (D : End k Y) (E : End k Z) (B : LinearMap.BilinForm k X) where
  U : X →ₗ[k] Y →ₗ[k] Z
  V : X →ₗ[k] Z →ₗ[k] Y
  left : ∀ a b y, V a (U b y) + V b (U a y) = B a b • y
  right : ∀ a b z, U a (V b z) + U b (V a z) = B a b • z
  du : ∀ a y, E (U a y) = U (N a) y + U a (D y)
  dv : ∀ a z, D (V a z) = V (N a) z + V a (E z)

variable {N : End k X} {D : End k Y} {E : End k Z} {B : LinearMap.BilinForm k X} (p : Plane N D E B)

def opposite : Plane N E D B := ⟨p.V,p.U,p.right,p.left,p.dv,p.du⟩

theorem dual [FiniteDimensional k X] (nd : B.Nondegenerate) (sym : ∀ a b, B a b = B b a)
    (rk : finrank k (range N) = 4) : ∃ (r : Fin 4 → range N) (s : Fin 4 → X),
    ∀ i j, B (r i).val (s j) = if i = j then 1 else 0 := by
  let r := Module.finBasisOfFinrankEq k (range N) rk
  choose f hf using fun i => LinearMap.exists_extend (r.coord i)
  refine ⟨r,fun i => (B.toDual nd).symm (f i),fun i j => ?_⟩
  rw [sym]
  change (B.toDual nd ((B.toDual nd).symm (f j))) (r i).val = _
  rw [LinearEquiv.apply_symm_apply]
  have t := DFunLike.congr_fun (hf j) (r i)
  simpa [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,eq_comm] using t

theorem one (y : Y) (kill : ∀ a ∈ range N, p.U a y = 0) (r : range N) (s : X) :
    p.V r.val (p.U s y) = B r.val s • y := by
  simpa only [kill _ r.property,map_zero,add_zero] using p.left r.val s y

theorem two (y : Y) (kill : ∀ a ∈ range N, p.U a y = 0) (a b : range N) (s t : X) :
    p.V b.val (p.U a.val (p.V s (p.U t y))) =
      B a.val s • B b.val t • y - B a.val t • B b.val s • y := by
  have h := eq_sub_of_add_eq (p.right a.val s (p.U t y))
  rw [h,one p y kill a,map_smul,map_sub,map_smul,map_smul,one p y kill b,one p y kill b]

theorem obstruction [FiniteDimensional k X] [FiniteDimensional k Y] (nd : B.Nondegenerate)
    (sym : ∀ a b, B a b = B b a) (rk : finrank k (range N) = 4) (dim : finrank k Y = 8)
    (rank : finrank k (range D) = 4) (y : Y) (ny : y ≠ 0) (dy : D y = 0)
    (kill : ∀ a ∈ range N, p.U a y = 0) : False := by
  obtain ⟨r,s,pair⟩ := dual nd sym rk
  apply bound D dim rank y ny (fun j => p.V (s (first j)) (p.U (s (second j)) y))
    (fun i => (p.V (r (second i)).val).comp (p.U (r (first i)).val))
  · intro j
    rw [p.dv,p.du,dy,map_zero,kill _ (mem_range_self N _),zero_add,map_zero,add_zero]
    rw [show p.V (N (s (first j))) (p.U (s (second j)) y) = _ from
      one p y kill ⟨_,mem_range_self N (s (first j))⟩ (s (second j))]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro i j
    rw [LinearMap.comp_apply,two p y kill,pair,pair,pair,pair]
    obtain ⟨u,v⟩ := indices i j
    by_cases h : i = j
    · subst j
      have a : first i ≠ second i := fun e => v ⟨e,e.symm⟩
      simp [a]
    split_ifs <;> simp_all

theorem kernel_step (iso : ∀ a ∈ range N, ∀ b ∈ range N, B a b = 0)
    (nil : ∀ a ∈ range N, N a = 0) (sq : ∀ a ∈ range N, ∀ y, p.V a (p.U a y) = 0)
    (s : Finset (range N)) (a : range N) (y : Y) (dy : D y = 0)
    (h : ∀ b ∈ s, p.U b.val y = 0) :
    E (p.U a.val y) = 0 ∧ p.V a.val (p.U a.val y) = 0 ∧ ∀ b ∈ s, p.V b.val (p.U a.val y) = 0 := by
  refine ⟨?_,sq _ a.property y,?_⟩
  · rw [p.du,nil _ a.property,dy,map_zero,LinearMap.zero_apply,map_zero,add_zero]
  intro b hb
  simpa only [iso _ b.property _ a.property,h b hb,map_zero,add_zero,zero_smul] using p.left b.val a.val y

theorem extend [FiniteDimensional k X] (N : End k X) (f : X →ₗ[k] Y)
    (hf : ∀ a ∈ Finset.univ.image (Module.finBasis k (range N)), f a.val = 0)
    (x : X) (hx : x ∈ range N) : f x = 0 := by
  let b := Module.finBasis k (range N)
  have e : f.comp (range N).subtype = 0 := b.ext fun i => hf (b i) (Finset.mem_image_of_mem b (Finset.mem_univ _))
  exact DFunLike.congr_fun e (⟨x,hx⟩ : range N)

theorem vacuum [FiniteDimensional k X] (iso : ∀ a ∈ range N, ∀ b ∈ range N, B a b = 0)
    (nil : ∀ a ∈ range N, N a = 0) (sq : ∀ a ∈ range N, ∀ y, p.V a (p.U a y) = 0)
    (sq' : ∀ a ∈ range N, ∀ z, p.U a (p.V a z) = 0) (start : ∃ y, y ≠ 0 ∧ D y = 0) :
    (∃ y, y ≠ 0 ∧ D y = 0 ∧ ∀ a ∈ range N, p.U a y = 0) ∨
    (∃ z, z ≠ 0 ∧ E z = 0 ∧ ∀ a ∈ range N, p.V a z = 0) := by
  classical
  have t (s : Finset (range N)) : (∃ y, y ≠ 0 ∧ D y = 0 ∧ ∀ a ∈ s, p.U a.val y = 0) ∨
      (∃ z, z ≠ 0 ∧ E z = 0 ∧ ∀ a ∈ s, p.V a.val z = 0) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y,ny,dy⟩ := start
      exact Or.inl ⟨y,ny,dy,by simp⟩
    | @insert a s _ ih =>
      simp only [Finset.forall_mem_insert]
      rcases ih with ⟨y,ny,dy,h⟩ | ⟨z,nz,ez,h⟩
      · by_cases e : p.U a.val y = 0
        · exact Or.inl ⟨y,ny,dy,e,h⟩
        exact Or.inr ⟨_,e,kernel_step p iso nil sq s a y dy h⟩
      · by_cases e : p.V a.val z = 0
        · exact Or.inr ⟨z,nz,ez,e,h⟩
        exact Or.inl ⟨_,e,kernel_step (opposite p) iso nil sq' s a z ez h⟩
  let b := Module.finBasis k (range N)
  let s := Finset.univ.image b
  rcases t s with ⟨y,ny,dy,h⟩ | ⟨z,nz,ez,h⟩
  · exact Or.inl ⟨y,ny,dy,extend N (p.U.flip y) h⟩
  · exact Or.inr ⟨z,nz,ez,extend N (p.V.flip z) h⟩

theorem exclude [FiniteDimensional k X] [FiniteDimensional k Y] [FiniteDimensional k Z]
    (nd : B.Nondegenerate) (sym : ∀ a b, B a b = B b a) (rk : finrank k (range N) = 4)
    (dy : finrank k Y = 8) (dz : finrank k Z = 8) (ry : finrank k (range D) = 4)
    (rz : finrank k (range E) = 4) (nil : N^2 = 0)
    (sq : ∀ a ∈ range N, ∀ y, p.V a (p.U a y) = 0)
    (sq' : ∀ a ∈ range N, ∀ z, p.U a (p.V a z) = 0) : False := by
  have start : ∃ y, y ≠ 0 ∧ D y = 0 := by
    have t := D.finrank_range_add_finrank_ker
    have : Nontrivial (ker D) := finrank_pos_iff.mp (by omega : 0 < finrank k (ker D))
    obtain ⟨y,hy⟩ := exists_ne (0 : ker D)
    exact ⟨y.val,fun e => hy (Subtype.ext e),mem_ker.mp y.property⟩
  have iso (a) (ha : a ∈ range N) (b) (hb : b ∈ range N) : B a b = 0 := by
    obtain ⟨y,ny,_⟩ := start
    have t := sq _ ((range N).add_mem ha hb) y
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,sq _ ha,sq _ hb,
      zero_add,add_zero] at t
    exact (smul_eq_zero.mp ((p.left a b y).symm.trans t)).resolve_right ny
  have n : ∀ a ∈ range N, N a = 0 := by rintro _ ⟨x,rfl⟩; exact DFunLike.congr_fun nil x
  rcases vacuum p iso n sq sq' start with ⟨y,ny,dy',hy⟩ | ⟨z,nz,dz',hz⟩
  · exact obstruction p nd sym rk dy ry y ny dy' hy
  · exact obstruction (opposite p) nd sym rk dz rz z nz dz' hz

end LieCharTwo.SpinPlane
