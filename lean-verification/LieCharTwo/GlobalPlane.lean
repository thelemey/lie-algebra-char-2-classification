import LieCharTwo.GlobalSection
import LieCharTwo.Note209

namespace LieCharTwo.GlobalPlane

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open SpecialIdeal

def plane (T : Frame k L n) (j l : Index n) : Submodule k L := T.H ⊔ T.X j ⊔ T.X l ⊔ T.X (j+l)

theorem sub (j l : I) : plane T (U j) (U l) ≤ d.alg.toSubmodule := by
  rw [plane,← map_add]
  exact sup_le (sup_le (sup_le (show T.H ≤ d.alg.toSubmodule by
    simpa only [Frame.H,map_zero] using d.sub 0) (d.sub j)) (d.sub l)) (d.sub _)

variable {v : Q} {w : I} (b : PlaneSection.Axis d.G w j l v)

include b in
theorem image : (plane T (U j) (U l)).map d.f = (central k v).toSubmodule := by
  have t (r) (g : d.G.χ r v = 0) : d.W r ≤ (central k v).toSubmodule := by
    intro x h
    apply SpecialSizes.mem.mpr
    rw [d.G.act _ b.tor _ _ h,g]
  have z := d.G.add _ b.tor 0 0
  rw [zero_add,PencilElimination.twice (k := k)] at z
  have e : T.H.map d.f = d.W 0 := by rw [Frame.H,d.wt,map_zero]
  rw [plane,← map_add,Submodule.map_sup,Submodule.map_sup,Submodule.map_sup,e,
    ← d.wt,← d.wt,← d.wt]
  exact le_antisymm (sup_le (sup_le (sup_le (t 0 z) (t j b.a)) (t l b.b))
    (t _ (by rw [d.G.add _ b.tor,b.a,b.b,zero_add])))
    (fun _ m => PlaneSection.cover d.G d.layers.internal b m)

def Factor (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] (V : Submodule k L)
    (M : Type*) [LieRing M] [LieAlgebra k M] :=
  ∃ (B : LieSubalgebra k L) (f : B →ₗ⁅k⁆ M), B.toSubmodule = V ∧ Function.Surjective f

include b in
theorem factor (J : LieIdeal k (central k v)) {M : Type*} [LieRing M] [LieAlgebra k M]
    (e : ((central k v) ⧸ J) ≃ₗ⁅k⁆ M) : Factor k L (plane T (U j) (U l)) M := by
  let V := plane T (U j) (U l)
  have f : V.map d.f = (central k v).toSubmodule := image d b
  have u := sub d j l
  have mem (x : L) (h : x ∈ V) : d.f x ∈ central k v := by
    change d.f x ∈ (central k v).toSubmodule; rw [← f]; exact ⟨_,h,rfl⟩
  let B : LieSubalgebra k L := { V with
    lie_mem' := by
      intro x y g h
      apply (GlobalSection.reflect d u (d.alg.lie_mem (u g) (u h))).mp
      rw [d.lie _ (u g) _ (u h),f]
      exact (central k v).lie_mem (mem x g) (mem y h) }
  let A : B →ₗ⁅k⁆ central k v := {
    toLinearMap := (d.f.comp B.toSubmodule.subtype).codRestrict (central k v).toSubmodule
      (fun x => mem _ x.property)
    map_lie' := by intro x y; exact Subtype.ext (d.lie _ (u x.property) _ (u y.property)) }
  have s : Function.Surjective A := by
    intro y
    have m : (y : Q) ∈ (central k v).toSubmodule := y.property
    rw [← f] at m
    obtain ⟨x,n,g⟩ := m
    exact ⟨⟨x,n⟩,Subtype.ext g⟩
  exact ⟨B,e.toLieHom.comp (J.mkQ.comp A),rfl,e.surjective.comp (J.toSubmodule.mkQ_surjective.comp s)⟩

end LieCharTwo.GlobalPlane
