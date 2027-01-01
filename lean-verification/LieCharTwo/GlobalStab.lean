import LieCharTwo.GlobalThin

namespace LieCharTwo.GlobalStab

open Module LinearMap FanoDirections PencilSwitch OddLayers GlobalSection SectionRadical

variable {k L Q : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [LieRing Q] [LieAlgebra k Q]
  [FiniteDimensional k L] [FiniteDimensional k Q] {n : ℕ}
  {T : Frame k L n} {i : Index n} {r : Index n → k} {U : I →+ Index n}
  (d : Local T i r U Q) {j l : I} {x : L}

open GlobalThin GlobalMaps

def vanish (V : Submodule k L) : Submodule k L where
  carrier := {x | ∀ y ∈ V, ⁅x,y⁆ = 0}
  zero_mem' := fun _ _ => zero_lie _
  add_mem' := fun {x y} a b z l => by rw [add_lie,a z l,b z l,zero_add]
  smul_mem' := fun c x m z l => by rw [smul_lie,m z l,smul_zero]

def line (T : Frame k L n) (i j : Index n) :=
  T.X j ⊓ vanish (K T i) ⊓ vanish (K T (j+i))

def plane (T : Frame k L n) (i j : Index n) := T.X j ⊓ vanish (line T i j)

theorem central {A : Submodule k (d.W l)} {V : Submodule k L} (t : Maps d l V A)
    (m : x ∈ T.X (U j)) :
    x ∈ vanish V ↔ ∀ y ∈ A, ⁅d.f x,(y : d.W l).val⁆ = 0 := by
  constructor
  · intro h y n
    obtain ⟨z,g,r⟩ := GlobalMaps.lift d t n
    rw [← r,← d.lie _ (d.sub _ m) _ (d.sub _ (t.sub g)),h z g,map_zero]
  intro h y n
  have b := d.sub _ (t.sub n)
  apply GlobalSection.zero d (d.alg.lie_mem (d.sub _ m) b)
  rw [d.lie _ (d.sub _ m) _ b]
  exact h (elem d (t.sub n)) ((t.test (t.sub n)).mp n)

theorem line_map (nj : j ≠ 0) (e : r (U j) = 0) :
    Maps d j (line T i (U j)) (k ∙ d.s j) := by
  obtain ⟨v,w,m,g⟩ := d.layers.mark j nj ((d.parity j).trans e)
  have f := d.layers.data.torus.2.1
  have b : d.G.χ (j+a) d.t = 1 := OddNeighbors.odd d.G d.layers.data m.even f rfl
  have y := GlobalThin.odd d ((d.parity a).symm.trans f)
  have z := GlobalThin.odd d ((d.parity (j+a)).symm.trans b)
  rw [g]
  refine ⟨fun x l => l.1.1,fun {x} hx => ?_⟩
  have t : U (j+a) = U j+i := by rw [map_add,d.axis]
  rw [d.axis] at y
  rw [t] at z
  constructor
  · intro l
    exact OddStabilizer.kernel d.G d.layers.data d.layers.rank f m (show j+a = j+a from rfl)
      (elem d hx) ((central d y hx).mp l.1.2) ((central d z hx).mp l.2)
  intro l
  obtain ⟨s,w⟩ := Submodule.mem_span_singleton.mp l
  have q : d.f x = s • (d.N j v : Q) := congrArg Subtype.val w.symm
  refine ⟨⟨hx,(central d y hx).mpr ?_⟩,(central d z hx).mpr ?_⟩
  · intro u l; rw [q,smul_lie,(OddLine.iff_zero d.G f m).mpr l,smul_zero]
  intro u l; rw [q,smul_lie,(OddLine.iff_zero d.G b m).mpr l,smul_zero]

theorem plane_map (nj : j ≠ 0) (e : r (U j) = 0) :
    Maps d j (plane T i (U j)) (OddStabilizer.Y d.G a (d.s j)) := by
  obtain ⟨v,w,m,g⟩ := d.layers.mark j nj ((d.parity j).trans e)
  have t := line_map d nj e
  rw [g] at t ⊢
  refine ⟨inf_le_left,fun {x} hx => ?_⟩
  rw [OddStabilizer.mem d.G d.layers.data m]
  constructor
  · intro l
    have q := (central d t hx).mp l.2 _ (Submodule.mem_span_singleton_self _)
    rw [← lie_skew,show (elem d hx : Q) = d.f x from rfl,q,neg_zero]
  intro b
  refine ⟨hx,(central d t hx).mpr ?_⟩
  intro u l
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp l
  change ⁅d.f x,s • (d.N j v : Q)⁆ = 0
  change ⁅(d.N j v : Q),d.f x⁆ = 0 at b
  rw [lie_smul,← lie_skew,b,neg_zero,smul_zero]

include d in
theorem sizes (nj : j ≠ 0) (e : r (U j) = 0) :
    finrank k (line T i (U j)) = 1 ∧ finrank k (plane T i (U j)) = 7 := by
  obtain ⟨v,w,m,g⟩ := d.layers.mark j nj ((d.parity j).trans e)
  rw [GlobalMaps.rank d (line_map d nj e),GlobalMaps.rank d (plane_map d nj e),g]
  exact ⟨finrank_span_singleton (OddLine.nonzero d.G m),OddStabilizer.dim d.G m⟩

end LieCharTwo.GlobalStab
