import LieCharTwo.CentralCommute
import LieCharTwo.CentralWitness
import LieCharTwo.PencilElimination
import LieCharTwo.PencilPolarization

namespace LieCharTwo.CentralClifford

open Module LinearMap PencilElimination

variable {k X U V : Type*} [Field k] [CharP k 2]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [CharP k 2] in
theorem extra (B : LinearMap.BilinForm k X) (nd : B.Nondegenerate)
    (dim : finrank k X = 8) (x d e : X) :
    ∃ b c, B x b = 0 ∧ B d b = 0 ∧ B e b = 0 ∧ B x c = 0 ∧ B d c = 0 ∧ B e c = 0 ∧ B b c ≠ 0 := by
  let f := (B x).prod ((B d).prod (B e))
  have t : finrank k (k × k × k) = 3 := by simp
  obtain ⟨S,hS⟩ := (ker f).exists_isCompl
  let M := S.projection (ker f) hS.symm
  have m : ker M = ker f := Submodule.ker_projection hS.symm
  have a := (range f).finrank_le
  have h := M.finrank_range_add_finrank_ker
  have j := f.finrank_range_add_finrank_ker
  rw [m] at h
  obtain ⟨b,hb,c,hc,nz⟩ := PencilPolarization.pair B nd M (by rw [m]; omega)
  have u (v) (hv : v ∈ ker M) : f v = 0 := mem_ker.mp (m ▸ hv : v ∈ ker f)
  exact ⟨b,c,congrArg Prod.fst (u b hb),congrArg (·.2.1) (u b hb),congrArg (·.2.2) (u b hb),
    congrArg Prod.fst (u c hc),congrArg (·.2.1) (u c hc),congrArg (·.2.2) (u c hc),nz⟩

omit [FiniteDimensional k U] in
theorem alternating (F : LinearMap.BilinForm k U) (s : ∀ a b, F a b = F b a)
    (R T : End k U) (r t c : k) (nc : c ≠ 0)
    (hr : ∀ a, F (R a) (R a) = r * F a a) (ht : ∀ a, F (T a) (T a) = t * F a a)
    (rel : ∀ a, R (T a) + T (R a) = c • a) (a : U) : F a a = 0 := by
  have add (u v) : F (u+v) (u+v) = F u u + F v v := by
    simp only [map_add,LinearMap.add_apply]
    rw [add_assoc,← add_assoc (F v u),s v u,twice (k := k),zero_add]
  have h := add (R (T a)) (T (R a))
  rw [rel,hr,ht,ht,hr,← mul_assoc,← mul_assoc t,mul_comm t,twice (k := k),map_smul,
    map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nc)).resolve_left nc

omit [CharP k 2] in
theorem half (A T : End k U) (dim : finrank k U = 8) (sq : ∀ a, A (A a) = 0)
    (rel : ∀ a, A (T a) + T (A a) = a) : finrank k (range A) = 4 := by
  have eq : range A = ker A := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact mem_ker.mpr (sq x)
    intro x hx
    exact ⟨T x,by simpa only [mem_ker.mp hx,map_zero,add_zero] using rel x⟩
  have r := A.finrank_range_add_finrank_ker
  rw [← eq,dim] at r
  omega

variable [IsAlgClosed k]

set_option maxHeartbeats 800000 in
theorem exclude (B : LinearMap.BilinForm k X) (N : End k X)
    (nd : B.Nondegenerate) (sym : ∀ a b, B a b = B b a)
    (adj : ∀ a b, B (N a) b = B a (N b)) (sq : ∀ a, N (N a) = 0)
    (x : X) (nx : x ≠ 0) (hx : N x = 0)
    (rk : 2 < finrank k (range N) ∨ (x ∉ range N ∧ N ≠ 0))
    (dim : finrank k X = 8) (du : finrank k U = 8) (dv : finrank k V = 16)
    (J : LinearMap.BilinForm k U) (jn : J.Nondegenerate) (js : ∀ a b, J a b = J b a)
    (P : U →ₗ[k] End k V) (weyl : ∀ a b y, P a (P b y) = P b (P a y) + J a b • y)
    (G : X → End k U) (q : X → k)
    (ga : ∀ a, B x a = 0 → ∀ u v, J (G a u) v = J u (G a v))
    (gs : ∀ a, B x a = 0 → ∀ u, G a (G a u) = q a • u)
    (gr : ∀ a b, B x a = 0 → B x b = 0 → ∀ u, G a (G b u) + G b (G a u) = B a b • u)
    (lifts : ∀ d e, B x d = 0 → B x e = 0 → B d e = 0 → B (N d) e ≠ 0 →
      ∀ s : k, ∃ (D H : End k V) (z : k), z ≠ 0 ∧
        (∀ a y, D (P a y) = P a (D y) + P (G d a + s • a) y) ∧
        (∀ a y, H (P a y) = P a (H y) + P (G e a) y) ∧
        ∀ y, D (H y) = H (D y) + z • y) : False := by
  obtain ⟨d,e,t,xd,xe,xt,dt,de,nz⟩ := CentralWitness.witness B N nd sym adj sq x nx hx rk
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (q d) (by decide : 0 < 2)
  obtain ⟨D,H,z,nz',ld,lh,sc⟩ := lifts d e xd xe de nz s
  let A := G d + s • LinearMap.id
  have a u : A u = G d u + s • u := rfl
  have zero u : A (A u) = 0 := by
    rw [a,a,map_add,map_smul,gs d xd,smul_add,smul_smul,← pow_two s,hs,add_comm (s • G d u),
      twice (k := k)]
  have ar u : A (G t u) + G t (A u) = u := by
    rw [a,a,map_add,map_smul,add_add_add_comm,gr d t xd xt,dt,one_smul,twice (k := k),add_zero]
  have sa u v : J (A u) v = J u (A v) := by
    rw [a,a,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,ga d xd,map_add,map_smul]
  have comm b c (xb : B x b = 0) (xc : B x c = 0) (bc : B b c = 0) u :
      G c (G b u) = G b (G c u) := by
    have h := gr b c xb xc u
    rw [bc,zero_smul,add_comm] at h
    exact (neg_eq_of_add_eq_zero_right (twice (k := k) (G c (G b u)))).symm.trans (neg_eq_of_add_eq_zero_right h)
  have ac b (xb : B x b = 0) (db : B d b = 0) u : G b (A u) = A (G b u) := by
    rw [a,a,map_add,map_smul,comm d b xd xb db]
  apply nz'
  refine CentralCommute.obstruction J P jn js weyl (n := 4) dv A (G e) D H
    (half A (G t) du zero ar) zero sa (ga e xe) (ac e xe de) ?_ ld lh z sc
  let F := J.comp (A.comp (G e)) LinearMap.id
  have fs u v : F u v = F v u := by
    change J (A (G e u)) v = J (A (G e v)) u
    rw [sa,ga e xe,ac e xe de,js]
  have sim b (xb : B x b = 0) (db : B d b = 0) (eb : B e b = 0) u :
      F (G b u) (G b u) = q b * F u u := by
    change J (A (G e (G b u))) (G b u) = q b * J (A (G e u)) u
    rw [← comm e b xe xb eb,← ac b xb db,ga b xb,gs b xb,map_smul,smul_eq_mul]
  obtain ⟨b,c,xb,db,eb,xc,dc,ec,bc⟩ := extra B nd dim x d e
  exact alternating F fs (G b) (G c) (q b) (q c) _ bc (sim b xb db eb) (sim c xc dc ec) (gr b c xb xc)

end LieCharTwo.CentralClifford
