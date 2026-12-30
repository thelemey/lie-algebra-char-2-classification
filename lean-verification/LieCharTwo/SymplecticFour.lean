import LieCharTwo.CentralWitness
import LieCharTwo.PencilElimination

namespace LieCharTwo.SymplecticFour

open Module LinearMap

variable {k E : Type*} [Field k] [CharP k 2] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  (B : LinearMap.BilinForm k E) (nd : B.Nondegenerate) (alt : B.IsAlt)
  (sym : ∀ x y, B x y = B y x) (dim : finrank k E = 4)

structure Frame (B : LinearMap.BilinForm k E) where
  x : E
  y : E
  z : E
  w : E
  xy : B x y = 1
  zw : B z w = 1
  xz : B x z = 0
  xw : B x w = 0
  yz : B y z = 0
  yw : B y w = 0

include nd alt sym dim in
theorem make : Nonempty (Frame B) := by
  let : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank k E)
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  obtain ⟨y,h⟩ := CentralWitness.dual _ nd x nx
  let f := (B x).prod (B y)
  have t := f.finrank_range_add_finrank_ker
  have d := Submodule.finrank_le (range f)
  rw [Module.finrank_prod,finrank_self] at d
  let : Nontrivial (ker f) := finrank_pos_iff.mp (by omega : 0 < finrank k (ker f))
  obtain ⟨⟨z,hz⟩,nz⟩ := exists_ne (0 : ker f)
  have xz : B x z = 0 := congrArg Prod.fst (mem_ker.mp hz)
  have yz : B y z = 0 := congrArg Prod.snd (mem_ker.mp hz)
  obtain ⟨w,a⟩ := CentralWitness.dual _ nd z (fun e => nz (Subtype.ext e))
  refine ⟨x,y,z,w + B x w • y + B y w • x,h,?_,xz,?_,yz,?_⟩
  · rw [map_add,map_add,map_smul,map_smul,sym z x,sym z y,xz,yz,smul_zero,smul_zero,add_zero,add_zero,a]
  · rw [map_add,map_add,map_smul,map_smul,h,alt x,smul_zero,add_zero,smul_eq_mul,mul_one,PencilElimination.twice (k := k)]
  rw [map_add,map_add,map_smul,map_smul,sym y x,h,alt y,smul_zero,add_zero,smul_eq_mul,mul_one,PencilElimination.twice (k := k)]

variable (f : Frame B)

def vectors (f : Frame B) : Fin 4 → E := ![f.x,f.y,f.z,f.w]
def mate : Fin 4 → Fin 4 := ![1,0,3,2]

theorem twice : ∀ j, mate (mate j) = j := by decide

omit [FiniteDimensional k E] [CharP k 2] in
include alt sym in
theorem pair (i j : Fin 4) : B (vectors B f i) (vectors B f (mate j)) = if i = j then 1 else 0 := by
  have yx := (sym f.y f.x).trans f.xy
  have wz := (sym f.w f.z).trans f.zw
  have zx := (sym f.z f.x).trans f.xz
  have wx := (sym f.w f.x).trans f.xw
  have zy := (sym f.z f.y).trans f.yz
  have wy := (sym f.w f.y).trans f.yw
  fin_cases i <;> fin_cases j <;> simp [vectors,mate,f.xy,f.xz,f.xw,f.yz,f.yw,f.zw,yx,wz,zx,wx,zy,wy,alt _]

omit [CharP k 2] [FiniteDimensional k E] in
include alt sym dim in
theorem basis : ∃ r : Basis (Fin 4) k E, ∀ i, r i = vectors B f i := by
  have a : LinearIndependent k (vectors B f) := by
    rw [Fintype.linearIndependent_iff]
    intro c e i
    have g := congrArg (fun x => B x (vectors B f (mate i))) e
    simpa [map_sum,LinearMap.sum_apply,pair B alt sym f] using g
  have t := a.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,dim])
  exact ⟨Basis.mk a (ge_of_eq t),by intro i; simp⟩

def phi (x y : E) : End k E := (B y).smulRight x + (B x).smulRight y

omit [FiniteDimensional k E] [CharP k 2] in
theorem apply (x y z : E) : phi B x y z = B y z • x + B x z • y := rfl

omit [FiniteDimensional k E] [CharP k 2] in
include alt sym dim in
theorem identity : phi B f.x f.y + phi B f.z f.w = 1 := by
  obtain ⟨r,e⟩ := basis B alt sym dim f
  apply r.ext
  intro i
  rw [e,LinearMap.add_apply,apply,apply,one_apply_eq_self]
  have yx := (sym f.y f.x).trans f.xy
  have wz := (sym f.w f.z).trans f.zw
  have zx := (sym f.z f.x).trans f.xz
  have wx := (sym f.w f.x).trans f.xw
  have zy := (sym f.z f.y).trans f.yz
  have wy := (sym f.w f.y).trans f.yw
  fin_cases i <;> simp [vectors,f.xy,f.xz,f.xw,f.yz,f.yw,f.zw,yx,wz,zx,wx,zy,wy,alt _]

def tau : End k E →ₗ[k] k where
  toFun A := B (A f.x) f.y + B (A f.z) f.w
  map_add' := by intros; simp only [LinearMap.add_apply,map_add]; abel
  map_smul' := by intros; simp only [LinearMap.smul_apply,map_smul,smul_add]; rfl

omit [FiniteDimensional k E] in
theorem scalar : tau B f 1 = 0 := by
  change B f.x f.y + B f.z f.w = 0
  rw [f.xy,f.zw,PencilElimination.twice (k := k)]

omit [FiniteDimensional k E] [CharP k 2] in
include alt sym dim in
theorem trace (u v : E) : tau B f (phi B u v) = B u v := by
  have g := congrArg (fun A : End k E => B (A u) v) (identity B alt sym dim f)
  change B (phi B u v f.x) f.y + B (phi B u v f.z) f.w = _
  simp only [LinearMap.add_apply,one_apply_eq_self,apply,map_add,map_smul,LinearMap.smul_apply,smul_eq_mul] at g ⊢
  rw [← g,sym f.y u,sym f.x u,sym f.z u,sym f.w u,sym f.x v,sym f.y v,sym f.z v,sym f.w v]
  ring

end LieCharTwo.SymplecticFour
