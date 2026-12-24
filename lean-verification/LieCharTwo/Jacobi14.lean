import Mathlib

namespace LieCharTwo

variable {k : Type*} [Field k] [CharP k 2]

/-- A cleared coordinate of Jacobi, valid as a polynomial identity in characteristic two. -/
theorem jacobi14_coordinate (ρ x y z p q v t w l : k) :
    let A := ρ + x
    let B := ρ + y
    let C := ρ + z
    let D := ρ + x + y
    let E := ρ + x + z
    let F := ρ + y + z
    let J := ρ + x + y + z
    let P := C * (C + ρ) * p * v + D * B * q * v + D * A * p * t
    let Q := B * (B + ρ) * q * w + E * C * p * w + E * A * q * l
    let R := A * (A + ρ) * t * l + F * C * v * l + F * B * t * w
    (p + q) * R * A * D * E +
      A * (A + ρ) * (v + t) * Q * D + J * v * Q * D * E + J * q * w * (v + t) * A * B * C * D +
      A * (A + ρ) * (w + l) * P * E + J * w * P * D * E + J * p * v * (w + l) * A * B * C * E = 0 := by
  dsimp only
  grind

end LieCharTwo
