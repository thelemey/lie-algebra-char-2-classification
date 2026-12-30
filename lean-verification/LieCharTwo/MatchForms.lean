import LieCharTwo.OrbitFive

namespace LieCharTwo.MatchForms

open Module LinearMap FirstPolar Transvections

variable {k E H : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E]
  [AddCommGroup H] [Module k H] (B : LinearMap.BilinForm k E) (C : LinearMap.BilinForm k H)

omit [CharP k 2] in
theorem basic (v : Basis (Fin 4) k E) (w : Basis (Fin 4) k H)
    (e : ∀ i j, B (v i) (v j) = C (w i) (w j)) : ∃ U : E ≃ₗ[k] H, ∀ x y, C (U x) (U y) = B x y := by
  let U := v.equiv w (Equiv.refl _)
  have t (i) : U (v i) = w i := by simp [U]
  have g : C.comp U.toLinearMap U.toLinearMap = B := by
    apply v.ext
    intro i
    apply v.ext
    intro j
    change C (U (v i)) (U (v j)) = B (v i) (v j)
    rw [t,t,e]
  exact ⟨U,fun x y => DFunLike.congr_fun (DFunLike.congr_fun g x) y⟩

variable [FiniteDimensional k E] [IsAlgClosed k]
  (nd : B.Nondegenerate) (alt : B.IsAlt) (sym : ∀ x y, B x y = B y x)

include nd alt sym in
theorem compare (U : E ≃ₗ[k] H) (u : ∀ x y, C (U x) (U y) = B x y)
    (D : LinearMap.BilinForm k E) (F : LinearMap.BilinForm k H) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ∀ x y, pol (diag D) x y = a * B x y) (q : ∀ x y, pol (diag F) x y = b * C x y) :
    ∃ (V : E ≃ₗ[k] H) (c : k), c ≠ 0 ∧ (∀ x y, C (V x) (V y) = B x y) ∧
      ∀ x, diag F (V x) = c^2 * diag D x := by
  let R := F.comp U.toLinearMap U.toLinearMap
  have t (x y) : pol (diag R) x y = b * B x y := by
    change diag F (U (x+y)) - diag F (U x) - diag F (U y) = _
    rw [map_add,← u,← q]; rfl
  obtain ⟨w,r,c,n,g⟩ := OrbitFive.match_forms B nd sym R D b a hb ha t p
  let S := LinearEquiv.ofBijective (move B w r) (Function.Involutive.bijective (involution B alt w r))
  refine ⟨S.trans U,c,n,fun x y => ?_,fun x => g x⟩
  change C (U (S x)) (U (S y)) = _
  rw [u]
  exact isometry B alt sym w r x y

end LieCharTwo.MatchForms
