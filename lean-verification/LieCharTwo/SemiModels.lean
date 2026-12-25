import LieCharTwo.SemiRecovery
import LieCharTwo.SemiGrowth
import LieCharTwo.SemiColumns

namespace LieCharTwo.SemiCounts

/- Replace the profiles of note 201 by actual matching classes. -/
variable (k : Type) [Field k] [DecidableEq k]

abbrev MatrixDecoration (s : ℕ) (b : List ℕ) := Σ j : Fin b.length, Σ i : Fin (quota s),
  Classes k (s-3+i.val) (slots (splitBlock b j)).get

noncomputable def decorationEquiv (s : ℕ) (b : List ℕ) : MatrixDecoration k s b ≃ Decoration s b :=
  Equiv.sigmaCongrRight fun j => Equiv.sigmaCongrRight fun i =>
    classify k (s-3+i.val) (bag_get (slots (splitBlock b j)))

abbrev MatrixLine (s m : ℕ) := Label (MatrixDecoration k s) s m

noncomputable def lineEquiv (s m : ℕ) : MatrixLine k s m ≃ Line s m :=
  Equiv.sigmaCongrRight fun l => decorationEquiv k s (blocks l.val)

abbrev Models (m : ℕ) := Boundary m ⊕ MatrixLine k 3 m ⊕ MatrixLine k 4 m ⊕
  MatrixLine k 5 m ⊕ MatrixLine k 6 m

noncomputable def modelEquiv (m : ℕ) : Models k m ≃ All m :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (lineEquiv k 3 m)
    (Equiv.sumCongr (lineEquiv k 4 m) (Equiv.sumCongr (lineEquiv k 5 m) (lineEquiv k 6 m))))

instance modelsFinite (m : ℕ) : Finite (Models k m) :=
  Finite.of_injective _ (modelEquiv k m).injective

theorem model_card (m : ℕ) : Nat.card (Models k m) = Nat.card (All m) :=
  Nat.card_congr (modelEquiv k m)

theorem model_columns (m : ℕ) : (columns m).sum = Nat.card (Models k m) := by
  rw [model_card,columns_total]

open PowerSeries Asymptotics Filter

theorem model_formula (m : ℕ) :
    (Nat.card (Models k m) : ℤ) = ↑(2*m-1 + (m-1)^2/4 : ℕ) +
      coeff m (fraction 3 + fraction 4 + fraction 5 + fraction 6) := by
  rw [model_card,formula]

theorem model_asymptotic :
    (fun m : ℕ => (Nat.card (Models k m) : ℝ) - (m : ℝ)^5/960) =O[atTop] (fun m => (m : ℝ)^4) := by
  simp only [model_card]
  exact asymptotic

end LieCharTwo.SemiCounts
