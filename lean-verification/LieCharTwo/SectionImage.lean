import LieCharTwo.SectionCut
import LieCharTwo.BinaryDiagonal

namespace LieCharTwo.SectionImage

open Module LinearMap FanoDirections SectionWeights FullEight SectionCut

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  {n : ℕ} {T : Frame k L n} (U : I →+ Index n) (p : Data T) (inj : Function.Injective U)
  (f : L →ₗ[k] Q) (h : Image U p f)

noncomputable def R (T : Frame k L n) (U : I →+ Index n) (f : L →ₗ[k] Q) (a : I) := (W T U a).map f

include inj in
theorem nz {a : I} (na : a ≠ 0) : U a ≠ 0 := fun u => na (inj (u.trans (map_zero U).symm))

include h in
theorem top : (⨆ a, R T U f a) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,m,rfl⟩ := h.onto x
  refine Submodule.iSup_induction (W T U) (motive := fun v => f v ∈ ⨆ a, R T U f a) m ?_
    (by simp) (by intro a b r t; rw [map_add]; exact Submodule.add_mem _ r t)
  intro a v hv; exact le_iSup (R T U f) a ⟨v,hv,rfl⟩

include h inj in
theorem faithful {a : I} (na : a ≠ 0) {x : L} (m : x ∈ W T U a) (e : f x = 0) : x = 0 := by
  obtain ⟨P,idP,kill⟩ := T.selector 0
  have t := (h.kill x (part T U _ m)).mp e
  exact (idP x (tor T U t.1)).symm.trans (kill _ (nz U inj na) x (sector T U a m))

include h inj in
theorem big (a : I) (na : a ≠ 0) : ∃ x ∈ R T U f a, x ≠ 0 := by
  obtain ⟨x,m,e⟩ := FullEight.nonzero p (nz U inj na)
  rw [← root T U na] at m
  exact ⟨_,⟨x,m,rfl⟩,fun g => e (faithful U p inj f h na m g)⟩

include h inj in
theorem size (a : I) (na : a ≠ 0) : finrank k (R T U f a) = 8 := by
  let d := f.comp (W T U a).subtype
  have m : Function.Injective d :=
    (injective_iff_map_eq_zero _).mpr fun x e => Subtype.ext (faithful U p inj f h na x.property e)
  have e : range d = R T U f a := by
    ext x; constructor
    · rintro ⟨v,rfl⟩; exact ⟨v,v.property,rfl⟩
    rintro ⟨v,t,rfl⟩; exact ⟨⟨v,t⟩,rfl⟩
  rw [← e,finrank_range_of_inj m,root T U na]
  exact p.full.2 _ (nz U inj na)

theorem inside {x : L} (m : x ∈ H T U) : x ∈ space T U :=
  part T U 0 (by rw [origin]; exact m)

include h in
theorem act {x : L} (m : x ∈ H T U) (a : I) {y : Q} (l : y ∈ R T U f a) :
    ⁅f x,y⁆ = p.χ (U a) x • y := by
  obtain ⟨v,r,rfl⟩ := l
  rw [← h.lie _ (inside U m) _ (part T U a r),p.act _ (tor T U m) _ _ (sector T U a r),map_smul]

include inj in
theorem select_pair {i j l : I} (ni : i ≠ 0) (nj : j ≠ 0) (ne : j ≠ i)
    (nl : i+l ≠ 0) (d : j ≠ i+l) :
    ∃ x ∈ H T U, p.χ (U j) x = 0 ∧ p.χ (U i) x ≠ 0 ∧ p.χ (U (i+l)) x ≠ 0 := by
  obtain ⟨x,m,u⟩ := SectionWeights.cross p (nz U inj nj) (nz U inj ni) (inj.ne ne)
  obtain ⟨y,t,v⟩ := SectionWeights.cross p (nz U inj nj) (nz U inj nl) (inj.ne d)
  have r : J T (U j) ≤ H T U := le_iSup (fun i => J T (U i)) j
  by_cases a : p.χ (U (i+l)) x = 0
  · by_cases b : p.χ (U i) y = 0
    · have z := (J T (U j)).add_mem m t
      exact ⟨_,r z,diag p _ _ z,by rwa [map_add,b,add_zero],by rwa [map_add,a,zero_add]⟩
    exact ⟨_,r t,diag p _ _ t,b,v⟩
  exact ⟨_,r m,diag p _ _ m,u,a⟩

open BinaryDiagonal

include h inj in
theorem single (i : Fin 3) : ∃ D ∈ envelope k Q,
    ∀ a : I, ∀ x ∈ R T U f a, D x = scalar k (a i) • x := by
  obtain ⟨j,l,ij,il,u,v,g,t⟩ := rest i
  obtain ⟨x,m,z,b,c⟩ := select_pair U p inj (BinaryDiagonal.nz i) (BinaryDiagonal.nz j) u v g
  let A := ad k Q (f x)
  let r (a : I) := p.χ (U a) x
  have s (a b : I) : r (a+b) = r a + r b := by simp only [r,map_add,p.sum]
  have d : A ∈ envelope k Q := ad_mem _
  refine ⟨_,(envelope k Q).smul_mem (r (bit i) * r (bit i + bit l))⁻¹
    ((envelope k Q).add_mem (square_mem d) ((envelope k Q).smul_mem (r (bit l)) d)),?_⟩
  intro a y hy
  have e : A y = r a • y := by simp only [A,ad_apply,act U p f h m _ hy,r]
  rw [LieDerivation.smul_apply,LieDerivation.add_apply,LieDerivation.smul_apply,square_apply,
    e,map_smul,e,smul_smul,smul_smul,← add_smul,smul_smul,isolate r s ij il t b c z]

include h inj in
theorem frame : ∃ S : Frame k Q 3, ∀ a : I, S.X a = R T U f a := by
  choose D m g using single U p inj f h
  let S := BinaryDiagonal.frame (R T U f) D m (top U p f h) (big U p inj f h) g
  have le (a : I) : R T U f a ≤ S.X a := fun x hx i => g i a x hx
  refine ⟨S,fun a => le_antisymm ?_ (le a)⟩
  obtain ⟨P,idP,kill⟩ := S.selector a
  intro x hx
  rw [← idP x hx]
  refine BinaryDiagonal.extend _ (top U p f h) (P := fun x => P x ∈ R T U f a)
    ?_ (by simp) (by intro y z u v; rw [map_add]; exact Submodule.add_mem _ u v) x
  intro b y hy
  by_cases e : b = a
  · subst b; rw [idP _ (le _ hy)]; exact hy
  rw [kill b e _ (le _ hy)]; exact Submodule.zero_mem _

end LieCharTwo.SectionImage
