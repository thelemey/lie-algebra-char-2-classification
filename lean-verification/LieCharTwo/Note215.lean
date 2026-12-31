import LieCharTwo.SwitchProjection
import LieCharTwo.GeneralRank

namespace LieCharTwo.Note215

open Module LinearMap SectionWeights FullEight SectionProjection SwitchTriple FanoDirections
  SectionCut SwitchRank

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  [FiniteDimensional k L] {T : Frame k L n} (p : Data T) (U : I →+ Index n) (inj : Function.Injective U)
  [IsAlgClosed k] [LieAlgebra.IsSimple k L]

def Row (m : ℕ) : Prop :=
  let Q := ((alg T U) ⧸ ideal U p)
  ⁅(⊤ : LieIdeal k (alg T U)), (⊤ : LieIdeal k (alg T U))⁆ = ⊤ ∧
  ideal U p = LieAlgebra.center k (alg T U) ∧ LieAlgebra.IsSimple k Q ∧ HasRank k Q 3 ∧
  finrank k Q = (if m = 1 then 58 else 59) ∧
  (∀ i, i ≠ 0 → finrank k ((J T (U i)).map (coords U p)) = min 2 m) ∧
  (2 ≤ m → H T U = T.H ∧ finrank k (Z U p) = m - 2) ∧
  (m = 2 → LieAlgebra.center k (alg T U) = ⊥)

theorem axes (h : 3 < n) : ∃ a b : Index n, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have g : i ≠ j := by simp [i,j]
  refine ⟨Pi.single i 1,Pi.single j 1,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · simpa using congrFun e i
  · simpa using congrFun e j
  simpa [g] using congrFun e i

include inj in
theorem one {i : I} (h : i ≠ 0) (u : Uniform T 1) :
    finrank k ((J T (U i)).map (coords U p)) = 1 := by
  obtain ⟨j,l,g⟩ := SwitchProjection.extend i h
  have w := SwitchProjection.lift U inj g
  obtain ⟨x,m,e⟩ := SectionWeights.cross p w.1 w.2.1 w.2.2.2.1
  have r := image_rank (J T (U i)) (coords U p)
  rw [u _ w.1] at r
  have v : (J T (U i)).map (coords U p) ≠ ⊥ := by
    intro z
    have t : coords U p x ∈ (J T (U i)).map (coords U p) := ⟨_,m,rfl⟩
    rw [z,Submodule.mem_bot] at t
    exact e (congrFun t j)
  have f : finrank k ((J T (U i)).map (coords U p)) ≠ 0 := mt Submodule.finrank_eq_zero.mp v
  omega

include inj in
theorem row {m : ℕ} (u : Uniform T m) (h : 1 ≤ m)
    (d : 2 ≤ m → ∀ a b c, Free a b c → Good p a b c) : Row p U m := by
  obtain ⟨s,S,e,_⟩ := SectionSimple.quotient U p inj
  refine ⟨SectionCenter.perfect U p inj,SectionCenter.center U p inj,s,GeneralRank.maximal e,?_⟩
  have r := SectionRows.dimensions U p inj
  by_cases a : m = 1
  · subst m
    exact ⟨r.1 u,fun _ n => one p U inj n u,fun _ => by omega,fun _ => by omega⟩
  have l : 2 ≤ m := by omega
  have g := SwitchProjection.large p U inj u l (d l)
  have y := SectionImage.nz U inj (BinaryDiagonal.nz 0)
  have f : 2 ≤ finrank k (J T (U (BinaryDiagonal.bit 0))) := by rwa [u _ y]
  refine ⟨by rw [if_neg a]; exact r.2 g,?_,fun _ => ⟨(SectionCommon.same U p inj y f).1,?_⟩,?_⟩
  · intro i ni
    rw [min_eq_left l]; exact SwitchProjection.exact_rank p U inj u l (d l) ni
  · rw [SectionCommon.size U p inj y f g,u _ y]
  intro z
  exact (SectionCommon.two U p inj y ((u _ y).trans z) g).2.2.2.2

include p in
theorem dimensions (h : 3 < n) :
    ∃ (m : ℕ) (S : Frame k L n) (q : Data S), 1 ≤ m ∧ Uniform T m ∧ Uniform S m ∧
      (m = 1 → Even (finrank k S.H)) ∧ (2 ≤ m → finrank k S.H = m + 1) ∧
      (m = 2 → finrank k S.H = 3 ∧ finrank k L = 8*2^n-5) ∧
      ∀ U : I →+ Index n, Function.Injective U → Row q U m := by
  obtain ⟨a,b,x,y,c⟩ := axes h
  let m := finrank k (J T a)
  have u : Uniform T m := by
    intro i r
    by_cases v : i = a
    · exact congrArg (fun j => finrank k (J T j)) v
    exact PlaneIntersection.uniform p r x v
  have l : 1 ≤ m := by
    obtain ⟨z,f,g⟩ := SectionWeights.cross p x y c
    by_contra! e
    have t : finrank k (J T a) = 0 := by change m = 0; omega
    rw [Submodule.finrank_eq_zero.mp t,Submodule.mem_bot] at f
    exact g (by rw [f,map_zero])
  by_cases e : m = 1
  · have w : Uniform T 1 := e ▸ u
    exact ⟨1,T,p,le_rfl,w,w,fun _ => SectionLines.even p w x,fun _ => by omega,fun _ => by omega,
      fun U inj => row p U inj w le_rfl (fun _ => by omega)⟩
  have r : 2 ≤ m := by omega
  have z : finrank k T.H = m + 1 := (PlaneSum.dimensions p x y c r).1
  obtain ⟨S,q,t,v,d⟩ := SwitchStep.maximize p u (by omega)
  exact ⟨m,S,q,l,u,v,fun g => (e g).elim,fun _ => t.trans z,
    fun g => PlaneSum.two q x y c ((v _ x).trans g),fun U inj => row q U inj v l (fun _ => d)⟩

end LieCharTwo.Note215
