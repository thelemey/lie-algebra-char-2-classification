import LieCharTwo.WeightComplement
import LieCharTwo.EvenMoves

namespace LieCharTwo.WeightSystem

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalMaps GlobalStab GlobalThin


open AxisSections PencilTable

theorem inverse (j : I) : ∃ g : d.W j →ₗ[k] L, ∀ x : d.W j, g x ∈ T.X (U j) ∧ d.f (g x) = x := by
  let F : T.X (U j) →ₗ[k] d.W j := (d.f.comp (T.X (U j)).subtype).codRestrict (d.W j)
    (fun x => GlobalSection.mem d x.property)
  have e : range F = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,h,g⟩ := GlobalSection.lift d x.property
    exact ⟨⟨y,h⟩,Subtype.ext g⟩
  obtain ⟨s,r⟩ := LinearMap.exists_rightInverse_of_surjective F e
  exact ⟨(T.X (U j)).subtype.comp s,fun x => ⟨(s x).property,
    congrArg Subtype.val (DFunLike.congr_fun r x : F (s x) = x)⟩⟩

variable {t : L} (h : Special T i r t)

structure System (T : Frame k L n) (i j : Index n) (t : L) (V : Type*)
    [AddCommGroup V] [Module k V] where
  B : LinearMap.BilinForm k V
  dim : finrank k V = 4
  alt : B.IsAlt
  nd : B.Nondegenerate
  w : V →ₗ[k] L
  root : L
  mem : ∀ x, w x ∈ K T j
  inside : root ∈ K T j
  bracket : ∀ x y, ⁅w x,w y⁆ = B x y • t
  central : ∀ x, ⁅root,w x⁆ = 0
  square : ∀ x ∈ T.X i, ⁅root,⁅root,x⁆⁆ = x

include h in
theorem make [IsAlgClosed k] (nj : j ≠ 0) (e : r (U j) = 0) :
    ∃ V : Submodule k (d.W j), Nonempty (System T i (U j) t V) := by
  have y := (d.parity j).trans e
  let B := form d.W d.G.χ j FanoDirections.a
  have a : B.IsAlt := by
    intro v
    change d.G.χ FanoDirections.a ⁅(v : Q),(v : Q)⁆ = 0
    rw [lie_self,map_zero]
  obtain ⟨v,z,m,g⟩ := d.layers.mark j nj y
  have p := d.layers.data
  have u := OddStabilizer.perp d.G p m
  have b := (SpecialForms.even d.G p nj y).2
  have s := (d.N j).finrank_range_add_finrank_ker
  rw [b,d.G.dim _ nj] at s
  have c : range (d.N j) ≤ ker (d.N j) := by
    rintro _ ⟨x,rfl⟩
    exact mem_ker.mpr (p.nil j x)
  obtain ⟨V,l,f,o⟩ := WeightComplement.four B (ker (d.N j)) a (by omega)
    (by rw [show B.orthogonal (ker (d.N j)) = range (d.N j) from u,b]) (u.symm ▸ c)
  obtain ⟨g,tg⟩ := inverse d j
  obtain ⟨w,hw,q⟩ := OddLine.normalized d.G p m
  have h₀ (x : d.W j) (b : x ∈ ker (d.N j)) : g x ∈ K T (U j) :=
    (GlobalMaps.member d (GlobalThin.maps d nj) (d.sub _ (tg x).1) (tg x).2).mpr b
  have h₁ (x : d.W j) : g x ∈ d.alg := d.sub _ (tg x).1
  have row (x : d.W j) (r : x ∈ ker (d.N j)) (y : d.W j) : ⁅g x,g y⁆ = B x y • t := by
    have ht : t ∈ d.alg := d.sub 0 (by rw [map_zero]; exact h.tor)
    apply d.eq (d.alg.lie_mem (h₁ _) (h₁ _)) (d.alg.smul_mem _ ht)
    rw [d.lie _ (h₁ _) _ (h₁ _),(tg x).2,(tg y).2,map_smul,EvenCentral.tor d h]
    exact (SpecialForms.row d.G p nj m.even x (mem_ker.mp r)).1 y
  refine ⟨V,⟨B.restrict V,f,fun x => a.self_eq_zero x.val,o,g.comp V.subtype,g w,
    fun x => h₀ _ (l x.property),h₀ _ (c hw),fun x y => row _ (l x.property) y.val,?_,?_⟩⟩
  · intro x
    have t : w ∈ B.orthogonal (ker (d.N j)) := u.symm ▸ hw
    have s : B w x.val = 0 := a.isRefl _ _ (t _ (l x.property))
    change ⁅g w,g x.val⁆ = 0
    rw [row _ (c hw),s,zero_smul]
  intro x hx
  have b : x ∈ T.X (U FanoDirections.a) := by rw [d.axis]; exact hx
  have bx := d.sub _ b
  apply d.eq (d.alg.lie_mem (h₁ w) (d.alg.lie_mem (h₁ w) bx)) bx
  rw [d.lie _ (h₁ w) _ (d.alg.lie_mem (h₁ w) bx),d.lie _ (h₁ w) _ bx,(tg w).2,
    ← d.G.restricted,q,d.G.act _ p.torus.1 _ _ (GlobalSection.mem d b),p.torus.2.1,one_smul]

end LieCharTwo.WeightSystem
