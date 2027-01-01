import LieCharTwo.MarkedTable
import LieCharTwo.FirstRank
import LieCharTwo.SpecialPoint

namespace LieCharTwo.RechartMark

open Module FanoDirections PencilTable PencilSwitch PencilNormal PencilTwist PencilElimination
  PencilPropagation PencilLocal PencilCoordinates SpecialShift SpecialGrading SpecialPencil OddNeighbors OddLayers OddMoves

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {W : I → Submodule k L} {G : Grading W} (h : Regular G) [IsAlgClosed k]
  (p : Base (table G h)) (s : DirectSum.IsInternal W) {i j l : I}

set_option maxHeartbeats 1000000


variable {t : L} {N : ∀ a, End k (W a)} {d : I → I → k} {r : ∀ a, W a}

omit [IsAlgClosed k] in
theorem lift (u : Layers G i N d t r) (ij : Pair i j) :
    ∃ a : J G t, a.val = j ∨ a.val = i+j := by
  rcases SpecialSizes.values G u.data.torus j with a|a
  · exact ⟨⟨j,ij.2.1,a⟩,Or.inl rfl⟩
  have b : G.χ (i+j) t = 0 := by
    rw [G.add _ u.data.torus.1,u.data.torus.2.1,a,twice (k := k)]
  exact ⟨⟨_,(plus ij).1,b⟩,Or.inr rfl⟩

theorem marked (B : I → I → k) (add : ∀ a b c, B a (b+c) = B a b + B a c) (diag : ∀ a, B a a = 0)
    (u : Layers G i N d t r) (g : PencilLabels.Free i j l)
    (e : ∀ a b, d (i+a) b = B i b / B i a + d a b) :
    ∃ P : MarkedTable k L, P.z = B i l / B i j := by
  obtain ⟨ij,il,jl,_,jl',j'l,j'l'⟩ := PencilEdges.pairs _ _ _ g
  obtain ⟨a,ha⟩ := lift u ij
  obtain ⟨b,hb⟩ := lift u il
  have n : a.val ≠ b.val := by
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb]
    · exact jl.2.2
    · exact jl'.2.2
    · exact j'l.2.2
    exact j'l'.2.2
  obtain ⟨X,hx⟩ := OddMoves.dual G u
  obtain ⟨q⟩ := OddAtlas.exists_atlas G u hx
  obtain ⟨f,w,T⟩ := GradedTable.exists_table G u hx q a
  refine ⟨⟨W,G,i,t,N,d,r,u,X,hx,q,a,b,n,f,w,T⟩,?_⟩
  have z : d a.val b.val = 0 :=
    (SpecialForms.vanish G u.data (SpecialForms.free G u.data
      ⟨a.property.1,b.property.1,n⟩ a.property.2 b.property.2)).mpr ⟨a.property.2,b.property.2⟩
  have v : B i a.val = B i j := by rcases ha with t|t <;> simp only [t,add,diag,zero_add]
  have y : B i b.val = B i l := by rcases hb with t|t <;> simp only [t,add,diag,zero_add]
  change G.χ b.val w = _
  rw [← FirstRank.label_value G u hx q a T.label b (fun t => n (congrArg Subtype.val t)),
    add_comm a.val i,e,z,add_zero,v,y]

include s in
theorem specialize (g : PencilLabels.Free i j l) (res : Note208.Result G h p) (dim : finrank k (W 0) = 3) :
    ∃ P : MarkedTable k L, P.z = p.β i l / p.β i j := by
  obtain ⟨w,z⟩ := SpecialDerivation.choose h p res g.1
  obtain ⟨b⟩ := SpecialShift.exists_coeff G w
  have c := SpecialPoint.chart h p s w res g.1 b z
  have m := SpecialSection.central h p s w res g.1 b z g
  obtain ⟨x,hx,_⟩ := SpecialTorus.exists_unique _ c
  have d := SpecialPoint.data h p s w res g.1 b z hx
  have r : Compatible (move b s) (SpecialPencil.op h p s w res g.1 b) := by
    intro a b c e x y
    exact Subtype.ext (SpecialDerivation.leibniz h p s w x y)
  obtain ⟨v,u⟩ := OddLayers.construct _ d (SpecialGrading.internal b s)
    ((iso b s 0).finrank_eq.symm.trans dim) m.1 r
  exact marked p.β p.add p.diag u g (SpecialPencil.sum h p w b)

end LieCharTwo.RechartMark
