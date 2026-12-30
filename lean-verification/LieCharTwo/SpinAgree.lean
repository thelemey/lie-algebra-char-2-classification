import LieCharTwo.SpinRelations

namespace LieCharTwo.SpinAgree

open Module LinearMap SpinCore CoreComm SpinRelations

variable {k S V : Type*} [Field k] [CharP k 2] [LieRing S] [LieAlgebra k S]
  [AddCommGroup V] [Module k V] (s : Diagram k S) (A B : S →ₗ[k] End k V)
  (a : Normal s A) (b : Normal s B) (e : EqualCore s A B)

include a b e in
theorem central_d (j : Fin 6) : Central (core s A a) (delta A B (s.d j)) := by
  constructor
  · exact comm s A B a b e.f (y := s.d j) (by rw [s.fd,map_zero,map_zero])
  · intro i
    apply comm s A B a b (e.u i) (y := s.d j)
    rcases s.ud i j with g | ⟨l,g⟩
    · rw [g,map_zero,map_zero]
    rw [g,e.r]
  intro i
  apply comm s A B a b (e.r i) (y := s.d j)
  rcases s.rd i j with g | ⟨l,g⟩
  · rw [g,map_zero,map_zero]
  rw [g,e.u]

include a b e in
theorem central_v (i : Fin 4) (m : Bool) (d : ∀ l, A (s.d l) = B (s.d l)) (h : A s.h = B s.h) :
    Central (core s A a) (delta A B (s.v m i)) := by
  have g (j : Fin 4) (x : S) (hx : x ∈ ({s.u j,s.r j} : Set S)) : A ⁅x,s.v m i⁆ = B ⁅x,s.v m i⁆ := by
    rcases s.uv j m i x hx with q|q|q|⟨l,q⟩
    · rw [q,map_zero,map_zero]
    · rw [q,e.t]
    · rw [q,map_add,map_add,h,e.t]
    rw [q,d]
  constructor
  · apply comm s A B a b e.f (y := s.v m i)
    rcases s.fv m i with r|r
    · rw [r,e.u]
    rw [r,e.r]
  · exact fun j => comm s A B a b (e.u j) (g j _ (by simp))
  exact fun j => comm s A B a b (e.r j) (g j _ (by simp))

variable [IsAlgClosed k] [FiniteDimensional k V] (dim : finrank k V = 32)

include dim a b e in
theorem diagonal (j : Fin 6) : A (s.d j) = B (s.d j) := by
  have c := central_d s A B a b e j
  apply Eq.symm
  apply sub_eq_zero.mp
  refine CoreComm.killed (core s A a) dim (delta A B (s.d j)) c (eigen s A B a b e.t (s.td j)) (A (s.d j)) ?_ ?_ ?_
  · intro x
    exact (show A s.f (A (s.d j) x) = A (s.d j) (A s.f x) by
      rw [apply_lie s A a,s.fd,map_zero,LinearMap.zero_apply,add_zero]).symm
  · intro x; exact LinearMap.congr_fun (a.d j) x
  intro x
  rw [show A (s.d j) + delta A B (s.d j) = B (s.d j) by unfold delta; abel]
  exact LinearMap.congr_fun (b.d j) x

include dim a b e in
theorem all : A = B := by
  have d := diagonal s A B a b e dim
  have h : A s.h = B s.h := by
    rw [← s.dd]
    exact propagate s A B a b (d _) (d _)
  have f (x : V) : A s.h (A s.f x) = A s.f (A s.h x) := by
    rw [apply_lie s A a,s.hf,map_zero,LinearMap.zero_apply,add_zero]
  have v (m : Bool) (i : Fin 4) : A (s.v m i) = B (s.v m i) := by
    have c := central_v s A B a b e i m d h
    apply Eq.symm
    apply sub_eq_zero.mp
    refine CoreComm.impossible (core s A a) dim (delta A B (s.v m i)) c ?_ (A s.h) f (eigen s A B a b h (s.hv m i))
    rcases s.tv m i with t|t
    · exact Or.inl (comm s A B a b e.t (y := s.v m i) (by rw [t,map_zero,map_zero]))
    exact Or.inr (eigen s A B a b e.t t)
  have g : A s.g = B s.g := by
    rw [← s.vv]
    exact propagate s A B a b (v _ _) (v _ _)
  have mem (x : S) (z : A x = B x) : x ∈ ker (A-B) := mem_ker.mpr (sub_eq_zero.mpr z)
  have u := s.span _ (mem _ h) (mem _ e.t) (mem _ e.f) (mem _ g)
    (fun i => mem _ (d i)) (fun i => mem _ (e.u i)) (fun i => mem _ (e.r i)) (fun m i => mem _ (v m i))
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (mem_ker.mp (show x ∈ ker (A-B) by rw [u]; trivial))

end LieCharTwo.SpinAgree
