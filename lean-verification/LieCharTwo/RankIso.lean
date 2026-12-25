import LieCharTwo.Witt
import LieCharTwo.LinearRows
import LieCharTwo.Sharp

namespace LieCharTwo.Model
open Module
variable {k : Type*} [Field k] [CharP k 2] {A B : Model k} {n : ℕ}

theorem transport (f : A.V ≃ₗ⁅k⁆ B.V) {D : LieDerivation k A.V A.V} (h : Generated D) :
    ∃ E : LieDerivation k B.V B.V, Generated E ∧ ∀ x, E (f x) = f (D x) := by
  induction h with
  | base x => exact ⟨_,.base (f x),fun y => by rw [ad_apply,ad_apply,LieEquiv.map_lie]⟩
  | add _ _ u v =>
    obtain ⟨E,hE,e⟩ := u
    obtain ⟨F,hF,g⟩ := v
    exact ⟨_,.add hE hF,fun x => by simp [e,g]⟩
  | smul r _ u =>
    obtain ⟨E,hE,e⟩ := u
    exact ⟨_,.smul r hE,fun x => by simp [e]⟩
  | bracket _ _ u v =>
    obtain ⟨E,hE,e⟩ := u
    obtain ⟨F,hF,g⟩ := v
    exact ⟨_,.bracket hE hF,fun x => by simp [LieDerivation.lie_apply,e,g]⟩
  | sq _ u =>
    obtain ⟨E,hE,e⟩ := u
    exact ⟨_,.sq hE,fun x => by simp [e]⟩

theorem transfer (h : A.Iso B) (T : Frame k A.V n) : Nonempty (Frame k B.V n) := by
  obtain ⟨f⟩ := h
  choose E hE e using fun i => transport (A := A) (B := B) f (D := T.op i) (T.inside i)
  refine ⟨⟨E,hE,?_,?_,?_⟩⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro r hr
    apply Fintype.linearIndependent_iff.mp T.independent r
    apply LieDerivation.ext; intro x
    have g := DFunLike.congr_fun hr (f x)
    apply (show Function.Injective f from f.injective)
    have sums {C : Model k} (H : Fin n → LieDerivation k C.V C.V) (u : C.V) :
        (∑ i, r i • H i) u = ∑ i, r i • H i u := by
      let a : LieDerivation k C.V C.V →ₗ[k] C.V := ⟨⟨fun D => D u,fun _ _ => rfl⟩,fun _ _ => rfl⟩
      exact map_sum a _ _
    rw [sums (C := B),LieDerivation.zero_apply] at g
    rw [sums (C := A),map_sum,LieDerivation.zero_apply,map_zero]
    simp only [e] at g
    simp only [map_smul]; exact g
  · intro i j y
    obtain ⟨x,rfl⟩ := (show Function.Surjective f from f.surjective) y
    rw [e,e,e,e,T.commute i j]
  · intro i y
    obtain ⟨x,rfl⟩ := (show Function.Surjective f from f.surjective) y
    rw [e,e,T.idem]

theorem rank_iso (h : A.Iso B) (a : A.rank n) : B.rank n := by
  refine ⟨transfer h a.1.some,fun m b => a.2 m ?_⟩
  exact transfer (A := B) (B := A) ⟨h.some.symm⟩ b.some

omit [CharP k 2] in
theorem dim_iso (h : A.Iso B) : A.dim = B.dim := h.some.toLinearEquiv.finrank_eq

theorem rankTwo_of_unique (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k]
    (uniq : ∀ X Y : Model k, X.rank 2 → Y.rank 2 → X.dim = Y.dim → X.dim ≠ 3 → X.Iso Y) :
    RankTwoList k := by
  obtain ⟨W,w,wr,first⟩ := Witt.first_row k
  obtain ⟨P,Q,p,q,pr,qr⟩ := PSL.middle_rows k
  obtain ⟨S,s,sr⟩ := Targets.rankTwoSharp k
  let R : Fin 4 → Model k := ![W,P,Q,S]
  refine ⟨W,P,Q,S,w,p,q,s,wr,pr,qr,sr,?_,?_⟩
  · intro X
    constructor
    · intro h
      have g : X.dim ∈ ({3,8,14,26} : Finset ℕ) := Frame.Characters.rank_two_dimensions h
      simp only [Finset.mem_insert,Finset.mem_singleton] at g
      rcases g with e | e | e | e
      · exact ⟨0,first X h e⟩
      · exact ⟨1,uniq X P h pr.1 (e.trans pr.2.1.symm) (by omega)⟩
      · exact ⟨2,uniq X Q h qr.1 (e.trans qr.2.1.symm) (by omega)⟩
      · exact ⟨3,uniq X S h sr.1 (e.trans sr.2.1.symm) (by omega)⟩
    · rintro ⟨i,h⟩
      apply rank_iso (A := R i) ⟨h.some.symm⟩
      fin_cases i
      · exact wr.1
      · exact pr.1
      · exact qr.1
      · exact sr.1
  · intro i j
    have dim (t : Fin 4) : (R t).dim = ![3,8,14,26] t := by
      fin_cases t
      · exact wr.2.1
      · exact pr.2.1
      · exact qr.2.1
      · exact sr.2.1
    constructor
    · intro h
      exact (by decide : Function.Injective (![3,8,14,26] : Fin 4 → ℕ))
        ((dim i).symm.trans ((dim_iso h).trans (dim j)))
    · rintro rfl; exact ⟨⟨⟨LinearMap.id,fun {_ _} => rfl⟩,id,fun _ => rfl,fun _ => rfl⟩⟩

end LieCharTwo.Model
