import LieCharTwo.Note215
import LieCharTwo.SectionRadical

namespace LieCharTwo.SectionEmbed

open FanoDirections SwitchTriple

variable {n : ℕ} {i j l : Index n}

def triple (i j l : Index n) : I →+ Index n where
  toFun x := x 0 • i + x 1 • j + x 2 • l
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,add_smul]; ac_rfl

theorem axes (i j l : Index n) : triple i j l a = i ∧ triple i j l b = j ∧ triple i j l c = l := by
  simp [triple,a,b,c]

theorem injective (g : Free i j l) : Function.Injective (triple i j l) := by
  obtain ⟨ni,nj,nl,ij,il,jl,e⟩ := g
  obtain ⟨x,y,z⟩ := axes i j l
  apply (injective_iff_map_eq_zero _).mpr
  intro t u
  have v : PencilLabels.Free a b c := by unfold PencilLabels.Free; decide
  rcases PencilZero.span _ _ _ v t with h|h|h|h|h|h|h|h
  · exact h
  all_goals rw [h] at u; simp only [map_add,x,y,z] at u
  · exact (ni u).elim
  · exact (nj u).elim
  · exact (nl u).elim
  · exact (SectionWeights.nz ij u).elim
  · exact (SectionWeights.nz il u).elim
  · exact (SectionWeights.nz jl u).elim
  rw [← add_assoc] at u
  exact (SectionWeights.nz e.symm u).elim

theorem extend (h : 3 < n) (x : i ≠ 0) (y : j ≠ 0) (e : i ≠ j) : ∃ t, Free i j t := by
  let V : Finset (Index n) := {0,i,j,i+j}
  have d : 4 < Fintype.card (Index n) := by
    have r : 2^3 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) h.le
    simp [Index,ZMod.card]
    <;> omega
  have b : V.card ≤ 4 := by
    have h₁ := Finset.card_insert_le (0 : Index n) ({i,j,i+j} : Finset (Index n))
    have h₂ := Finset.card_insert_le i ({j,i+j} : Finset (Index n))
    have h₃ := Finset.card_insert_le j ({i+j} : Finset (Index n))
    rw [Finset.card_singleton] at h₃
    unfold V
    omega
  have u : ∃ t, t ∉ V := by
    by_contra! p
    have w : V = Finset.univ := Finset.eq_univ_of_forall p
    rw [w,Finset.card_univ] at b
    omega
  obtain ⟨t,m⟩ := u
  simp only [V,Finset.mem_insert,Finset.mem_singleton,not_or] at m
  exact ⟨t,x,y,m.1,e,Ne.symm m.2.1,Ne.symm m.2.2.1,m.2.2.2⟩

theorem through (h : 3 < n) (x : i ≠ 0) (y : j ≠ 0) (e : i ≠ j) (l : Index n) :
    ∃ U : I →+ Index n, Function.Injective U ∧ U a = i ∧ U b = j ∧ ∃ w, U w = l := by
  by_cases f : Free i j l
  · obtain ⟨r,s,t⟩ := axes i j l
    exact ⟨_,injective f,r,s,c,t⟩
  obtain ⟨t,g⟩ := extend h x y e
  obtain ⟨r,s,_⟩ := axes i j t
  refine ⟨_,injective g,r,s,?_⟩
  by_cases u : l = 0
  · exact ⟨0,(map_zero _).trans u.symm⟩
  by_cases v : i = l
  · exact ⟨a,r.trans v⟩
  by_cases w : j = l
  · exact ⟨b,s.trans w⟩
  exact ⟨a+b,by rw [map_add,r,s]; exact (Classical.byContradiction fun q => f ⟨x,y,u,e,v,w,Ne.symm q⟩)⟩

theorem other (h : 3 < n) (i : Index n) : ∃ j : Index n, j ≠ 0 ∧ i ≠ j := by
  obtain ⟨u,v,x,y,z⟩ := Note215.axes h
  by_cases t : i = u
  · exact ⟨v,y,by rwa [t]⟩
  exact ⟨u,x,t⟩

end LieCharTwo.SectionEmbed
