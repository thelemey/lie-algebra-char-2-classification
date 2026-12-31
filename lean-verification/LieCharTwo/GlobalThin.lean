import LieCharTwo.GlobalMaps

namespace LieCharTwo.GlobalThin

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalMaps

def K (T : Frame k L n) (a : Index n) : Submodule k L :=
  Submodule.span k {x | x ∈ T.X a ∧ Thin (T.X a) x}

theorem sub (T : Frame k L n) (a : Index n) : K T a ≤ T.X a := Submodule.span_le.mpr fun _ h => h.1

theorem test (nj : j ≠ 0) (m : x ∈ T.X (U j)) :
    Thin (T.X (U j)) x ↔ elem d m ∈ ker (d.N j) := by
  rw [GlobalMaps.thin d m]
  exact ⟨AxisCriterion.forward d.G _ (d.layers.data.nil j) (d.pencil _ nj) (elem d m),
    AxisCriterion.reverse d.G _ (d.pencil _ nj) (elem d m)⟩

theorem maps (nj : j ≠ 0) : Maps d j (K T (U j)) (ker (d.N j)) := by
  let f : T.X (U j) →ₗ[k] d.W j := (d.f.comp (T.X (U j)).subtype).codRestrict (d.W j)
    (fun x => GlobalSection.mem d x.property)
  let A := (ker (d.N j)).comap f
  have h : K T (U j) ≤ A.map (T.X (U j)).subtype := by
    apply Submodule.span_le.mpr
    rintro x ⟨hx,t⟩
    exact ⟨⟨x,hx⟩,(test d nj hx).mp t,rfl⟩
  refine ⟨sub _ _,fun {x} m => ⟨fun l => ?_,fun t => Submodule.subset_span
    ⟨m,(test d nj m).mpr t⟩⟩⟩
  obtain ⟨y,v,e⟩ := h l
  have z : y = ⟨x,m⟩ := Subtype.ext e
  subst y
  exact v

theorem odd (a : r (U j) = 1) : Maps d j (K T (U j)) (range (d.N j)) := by
  have w := (d.parity j).trans a
  rw [(OddNeighbors.image d.G d.layers.data d.layers.rank w).2]
  exact maps d (OddNeighbors.nz d.G d.layers.data w)

include d in
theorem odd_size (a : r (U j) = 1) : finrank k (K T (U j)) = 4 :=
  (GlobalMaps.rank d (odd d a)).trans
    (OddNeighbors.image d.G d.layers.data d.layers.rank ((d.parity j).trans a)).1

include d in
theorem even_size (nj : j ≠ 0) (a : r (U j) = 0) : finrank k (K T (U j)) = 6 := by
  rw [GlobalMaps.rank d (maps d nj)]
  have t := (d.N j).finrank_range_add_finrank_ker
  rw [d.G.dim j nj,(SpecialForms.even d.G d.layers.data nj ((d.parity j).trans a)).2] at t
  omega

end LieCharTwo.GlobalThin
