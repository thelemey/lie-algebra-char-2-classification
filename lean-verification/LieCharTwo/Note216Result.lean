import LieCharTwo.GlobalPlane
import LieCharTwo.Note216

namespace LieCharTwo.Note216Result

open Module LinearMap AxisSections GlobalBracket

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {n : ℕ} {T : Frame k L n} {i : Index n} {r : Index n → k} {t : L} (p : Special T i r t)

open GlobalPlane

def Planes (T : Frame k L n) (r : Index n → k) :=
  ∀ j l, j ≠ 0 → l ≠ 0 → j ≠ l →
    ((r j = 0 ∧ r l = 0) → Factor k L (plane T j l) (PSL.G k 0)) ∧
    (¬ (r j = 0 ∧ r l = 0) → Factor k L (plane T j l) (Sp8.Q k))

variable [IsAlgClosed k]

include p in
theorem planes : Planes T r := by
  intro j l nj nl e
  obtain ⟨U,x,y,B,Z,g,h,⟨d⟩⟩ := p.sections j l
  subst j; subst l
  have b : PencilTwist.Pair x y := ⟨fun a => nj (by rw [a,map_zero]),
    fun a => nl (by rw [a,map_zero]),fun a => e (by rw [a])⟩
  have f := d.layers.data
  have w := d.layers.internal
  have a := d.layers.tor
  constructor
  · rintro ⟨m,u⟩
    have q := (d.parity x).trans m
    have z := (d.parity y).trans u
    have axis : PlaneSection.Axis d.G FanoDirections.a x y d.t :=
      ⟨SpecialForms.free d.G f b q z,f.torus.1,f.torus.2.1,q,z⟩
    obtain ⟨s⟩ := SpecialFactor.sl_three d.G f w a
    exact factor d axis _ s
  intro n
  have c : ¬ (d.G.χ x d.t = 0 ∧ d.G.χ y d.t = 0) := by rwa [d.parity,d.parity]
  obtain ⟨_,u,v,axis,_,_,_,⟨s⟩,_⟩ := Note209.outside d.G f w a b c
  exact factor d axis _ s

theorem note [LieAlgebra.IsSimple k L] (q : FullEight.Data T) (h : 3 < n)
    (u : SwitchRank.Uniform T 2) (ni : i ≠ 0) :
    ∃ (S : Frame k L n) (r : Index n → k) (t : L), Special S i r t ∧ Planes S r ∧
      Note216.Filter (⊤ : Submodule k L) (2^(n-1)) 0 (F S i r) ∧
      Note216.Filter (envelope k L).toSubmodule (2^(n-1)) (n-3) (GlobalEnvelope.E S i r) := by
  obtain ⟨S,b,v,m,x⟩ := Note216.filtration q h u ni
  exact ⟨S,b,v,m,planes m,x⟩

end LieCharTwo.Note216Result
