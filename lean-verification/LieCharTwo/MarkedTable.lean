import LieCharTwo.TableLabels
import LieCharTwo.TableMark

namespace LieCharTwo

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

/-- Two distinguished even labels fix the parameter and the marking of the quadratics. -/
structure MarkedTable (k L : Type*) [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] where
  W : I → Submodule k L
  G : Grading W
  i : I
  t : L
  N : ∀ j, End k (W j)
  d : I → I → k
  r : ∀ j, W j
  p : Layers G i N d t r
  X : ∀ j : J G t, W j.val
  h : ∀ j : J G t, ⁅(r j.val : L),(X j : L)⁆ = t
  q : Atlas G p X
  j : J G t
  l : J G t
  ne : j.val ≠ l.val
  f : SymplecticFour.Frame (B G p q j)
  w : L
  T : Table G p q j f w

end LieCharTwo

namespace LieCharTwo.MarkedTable

open Module LinearMap FanoDirections PencilSwitch OddMoves OddLayers OddAtlas OddShifts GradedForm GradedTable

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

theorem exists_mark [IsAlgClosed k] {W : I → Submodule k L} (G : Grading W) {i : I} {t : L}
    {N : ∀ j, End k (W j)} {d : I → I → k} {r : ∀ j, W j}
    (p : Layers G i N d t r) :
    ∃ P : MarkedTable k L, P.W = W ∧ P.t = t ∧ P.i = i := by
  obtain ⟨X,h⟩ := OddMoves.dual G p
  obtain ⟨q⟩ := OddAtlas.exists_atlas G p h
  obtain ⟨j,l,n⟩ := OddTransport.pair G p
  obtain ⟨f,w,T⟩ := GradedTable.exists_table G p h q j
  exact ⟨⟨W,G,i,t,N,d,r,p,X,h,q,j,l,n,f,w,T⟩,rfl,rfl,rfl⟩

variable (P : MarkedTable k L)

abbrev E := ↥(range (P.N P.i))
abbrev even := J P.G P.t
noncomputable abbrev form := B P.G P.p P.q P.j
noncomputable abbrev z := P.G.χ P.l.val P.w
noncomputable abbrev quad := FirstClass.Q P.G P.p P.q P.j P.l P.w (P.j.val+P.i) (LieAlgebra.ad k L)
noncomputable abbrev V := OddShifts.V P.G P.p P.q
noncomputable abbrev Z := OddAtlas.Z P.G P.p P.q
noncomputable abbrev low := OddShifts.low P.G P.p P.q
noncomputable abbrev high := OddShifts.high P.G P.p P.q
noncomputable abbrev rep := GradedRep.Rep P.G P.p P.q
noncomputable abbrev pos := M P.G P.N P.t
noncomputable abbrev mid := Y P.G P.i P.t P.r
noncomputable abbrev top := U P.G P.t P.r

theorem free : PencilLabels.Free P.i P.j.val P.l.val :=
  SpecialForms.free P.G P.p.data ⟨P.j.property.1,P.l.property.1,P.ne⟩ P.j.property.2 P.l.property.2

theorem chart : ∃ U : P.W 0 ≃ₗ[k] k × k × k,
    ∀ x, U x = (P.G.χ P.i x,P.G.χ P.j.val x,P.G.χ P.l.val x) :=
  TableLabels.chart (fun a => (P.G.χ a).comp (P.W 0).subtype)
    (fun x e => Subtype.ext (P.G.sep _ x.property e)) (fun x => P.G.add _ x.property) P.p.tor P.free

theorem parameter : P.z ≠ 0 ∧ P.z ≠ 1 :=
  ⟨P.T.label.nz P.l,(GradedLabels.parameter P.G P.p P.q P.j P.T.label P.l P.ne).2.1⟩

theorem marked : MarkedFour.Mark P.form P.quad :=
  TableMark.mark P.G P.p P.h P.q P.j P.l P.T P.ne

end LieCharTwo.MarkedTable
