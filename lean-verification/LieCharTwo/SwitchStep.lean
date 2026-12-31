import LieCharTwo.SwitchGain
import LieCharTwo.SwitchRank
import LieCharTwo.SwitchFamily
import LieCharTwo.SwitchSquare

namespace LieCharTwo.SwitchStep

open Module LinearMap SectionWeights FullEight

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L] {n : ℕ}
  [FiniteDimensional k L] {T : Frame k L n} (p : Data T) {i a b c : Index n}

open Filter SwitchTriple SwitchGain SwitchRank

def support (p : Data T) : Set (Index n × Index n × Index n) :=
  {z | Good p z.1 z.2.1 z.2.2}

theorem point (r : 3 ≤ finrank k T.H) (g : Free a b c) (h : ¬ Good p a b c) :
    ∃ z ∈ T.H, p.χ a z = 0 ∧ p.χ b z = 0 ∧ p.χ c z = 0 ∧ ∃ i, i ≠ 0 ∧ i ≠ a ∧ p.χ i z ≠ 0 := by
  let A := ((p.χ a).prod (p.χ b)).comp T.H.subtype
  have n : ker A ≠ ⊥ := by
    intro w
    have e := LinearMap.finrank_le_finrank_of_injective (ker_eq_bot.mp w)
    simp only [Module.finrank_prod,finrank_self] at e
    omega
  obtain ⟨z,m,ne⟩ := (Submodule.ne_bot_iff _).mp n
  change (p.χ a z,p.χ b z) = ((0,0) : k × k) at m
  have u := (Prod.mk.inj m).1
  have v := (Prod.mk.inj m).2
  have w : ¬ ∀ i, p.χ i z = 0 := fun e => ne (Subtype.ext (p.sep _ z.property e))
  obtain ⟨i,t⟩ := not_forall.mp w
  refine ⟨z,z.property,u,v,bad p g h z.property u v,i,?_,fun e => t (by rwa [e]),t⟩
  rintro rfl
  have f := p.sum 0 0 z
  rw [zero_add] at f
  exact t (add_left_cancel ((add_zero (p.χ 0 z)).trans f)).symm

theorem transport (u : SwitchAxis.Axis T i) (d : Data (SwitchFrame.frame u)) {q : Index n → k}
    (P : SwitchCurve.Path q) (t : k) (e : u.c = fun b => P.c b t) (h : test p P i a b c t) :
    Good d a b c := by
  have g (x : L) (m : x ∈ T.H) (j : Index n) :
      d.χ j (SwitchAxis.F u x) = shift p P i j t x := by
    have l : SwitchAxis.F u x ∈ (SwitchFrame.frame u).H := by rw [SwitchFrame.H]; exact ⟨x,m,rfl⟩
    by_cases z : j = 0
    · subst j
      have zero (r : Index n → L →ₗ[k] k) (a : ∀ i j x, r (i+j) x = r i x + r j x) (y : L) :
          r 0 y = 0 := SwitchDiagonal.zero (fun i => r i y) (fun i j => a i j y)
      have f : u.c 0 = 0 := SwitchDiagonal.zero u.c u.add
      rw [e] at f
      simp only [shift,LinearMap.add_apply,LinearMap.smul_apply,zero _ p.sum,zero _ d.sum,f,zero_smul,add_zero]
    obtain ⟨y,hy,ny⟩ := FullEight.nonzero p z
    have w : SwitchAxis.F u y ∈ (SwitchFrame.frame u).X j := by
      rw [SwitchFrame.weight]; exact ⟨y,hy,rfl⟩
    have nz : SwitchAxis.F u y ≠ 0 := fun h =>
      ny ((SwitchAxis.bijective u).1 (h.trans (map_zero _).symm))
    have f := (d.act _ l j _ w).symm.trans (SwitchAxis.tor p u hy m)
    rw [e] at f
    exact smul_left_injective k nz f
  intro r s l B
  apply h r s l
  intro x m
  have u' : SwitchAxis.F u x ∈ (SwitchFrame.frame u).H := by rw [SwitchFrame.H]; exact ⟨x,m,rfl⟩
  simpa only [g _ m] using B _ u'

variable [LieAlgebra.IsSimple k L] [IsAlgClosed k]

theorem increase {m : ℕ} (rank : Uniform T m) (r : 3 ≤ finrank k T.H) (g : Free a b c) (h : ¬ Good p a b c) :
    ∃ (S : Frame k L n) (d : Data S), Uniform S m ∧ support p ⊆ support d ∧ Good d a b c := by
  obtain ⟨z,m,u,v,w,i,n,e,l⟩ := point p r g h
  obtain ⟨x,hx,q,f,s,P,t,ht,h₁⟩ := SwitchSquare.path p n g.1 e
  have k₁ := open_test p P i a b c (gain p P m l u v w g ht h₁)
  have k₂ : ∀ᶠ t : k in cofinite, ∀ j r s, Good p j r s → test p P i j r s t := by
    apply eventually_all.mpr
    intro j; apply eventually_all.mpr
    intro r; apply eventually_all.mpr
    intro s
    by_cases y : Good p j r s
    · filter_upwards [keep p P i y] with t t' _; exact t'
    exact Eventually.of_forall fun _ h => (y h).elim
  obtain ⟨t,⟨u,hv,eq,pairs⟩,tk,tp⟩ := ((SwitchFamily.generic p x hx P f s).and (k₁.and k₂)).exists
  obtain ⟨d⟩ := FullEight.make _ (SwitchFrame.self p u) (SwitchFrame.full p u) pairs
  exact ⟨_,d,preserve p u d n rank,fun j hj =>
    transport p u d P t eq (tp j.1 j.2.1 j.2.2 hj),transport p u d P t eq tk⟩

include p in
theorem maximize {m : ℕ} (rank : Uniform T m) (r : 3 ≤ finrank k T.H) : ∃ (S : Frame k L n) (d : Data S),
    finrank k S.H = finrank k T.H ∧ Uniform S m ∧ ∀ a b c, Free a b c → Good d a b c := by
  let A := {s : Set (Index n × Index n × Index n) | ∃ (S : Frame k L n) (d : Data S), Uniform S m ∧ s = support d}
  have t : support p ∈ A := ⟨T,p,rank,rfl⟩
  obtain ⟨_,⟨⟨S,d,hs,rfl⟩,max⟩⟩ := Set.Finite.exists_maximalFor id A (Set.toFinite _) ⟨_,t⟩
  have eq : finrank k S.H = finrank k T.H := by
    have x := T.dim_full p.full
    have y := S.dim_full d.full
    omega
  refine ⟨S,d,eq,hs,fun a b c g => ?_⟩
  by_contra v
  obtain ⟨R,f,hf,j,h⟩ := increase d hs (by omega) g v
  have w : support f ∈ A := ⟨R,f,hf,rfl⟩
  exact v ((show support f ⊆ support d from max w j) (show (a,b,c) ∈ support f from h))

end LieCharTwo.SwitchStep
