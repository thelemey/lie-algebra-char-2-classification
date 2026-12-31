import LieCharTwo.SpinScalar
import LieCharTwo.PencilTable

namespace LieCharTwo.WordShift

open Module LinearMap

variable {k V J A : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A]
  (D : J → End k V) (s : J → A)

def op (w : List J) := (w.map D).prod
def step (w : List J) := (w.map s).sum

theorem swap (F : End k V) (h : ∀ j, D j * F = F * D j) (w : List J) :
    op D w * F = F * op D w := by
  induction w with
  | nil => simp [op]
  | cons j w ih =>
    simp only [op,List.map_cons,List.prod_cons]
    change D j * op D w * F = F * (D j * op D w)
    rw [mul_assoc,ih,← mul_assoc,h,mul_assoc]

variable (sq : ∀ j, D j * D j = 1) (comm : ∀ j l, D j * D l = D l * D j)

include sq comm in
theorem involution (w : List J) : op D w * op D w = 1 := by
  induction w with
  | nil => simp [op]
  | cons j w ih =>
    simp only [op,List.map_cons,List.prod_cons]
    change D j * op D w * (D j * op D w) = 1
    rw [mul_assoc,← mul_assoc (op D w),swap D _ (fun l => comm l j),mul_assoc,ih,mul_one,sq]

variable (W : A → Submodule k V)
  (move : ∀ j a, ∀ x ∈ W a, D j x ∈ W (s j + a))

include move in
theorem shift (w : List J) (a : A) (x : V) (m : x ∈ W a) : op D w x ∈ W (step s w + a) := by
  induction w with
  | nil => simpa [op,step] using m
  | cons j w ih =>
    simp only [op,step,List.map_cons,List.prod_cons,List.sum_cons]
    change D j (op D w x) ∈ W (s j + step s w + a)
    rw [add_assoc]
    exact move j _ _ ih

variable {X : Type*} [AddCommGroup X] [Module k X]
  {a : A} (P : X →ₗ[k] End k (W a)) (F : X → End k V)
  (lift : ∀ y (x : W a), F y x = (P y x : V))
  (central : ∀ j y, D j * F y = F y * D j)
  (rigid : SpinScalar.TrivialComm P)

include sq comm move lift central rigid in
theorem loop [CharP k 2] (w : List J) (e : step s w = 0) (x : V) (m : x ∈ W a) :
    op D w x = x := by
  let R : End k (W a) := (op D w).restrict
    (fun z hz => by simpa only [e,zero_add] using shift D s W move w a z hz)
  have f (z : W a) : R (R z) = z := by
    apply Subtype.ext
    exact DFunLike.congr_fun (involution D sq comm w) z.val
  have g (y : X) (z : W a) : R (P y z) = P y (R z) := by
    apply Subtype.ext
    change op D w (P y z : V) = (P y (R z) : V)
    rw [← lift,← lift]
    exact DFunLike.congr_fun (swap D (F y) (fun j => central j y) w) z.val
  have u := rigid (R - 1) (by
    intro z
    change R (R z - z) - (R z - z) = 0
    rw [map_sub,f]
    have h : z - R z = R z - z := by
      rw [← neg_sub (R z) z,← neg_one_smul k]
      rw [PencilTable.minus,one_smul]
    rw [h,sub_self]) (by
      intro y z
      change R (P y z) - P y z = P y (R z - z)
      rw [map_sub,g]) ⟨x,m⟩
  exact congrArg Subtype.val (sub_eq_zero.mp u : R ⟨x,m⟩ = ⟨x,m⟩)

include sq comm move lift central rigid in
theorem independent [CharP k 2] (twice : ∀ u : A, u+u = 0)
    (w v : List J) (e : step s w = step s v) (x : V) (m : x ∈ W a) : op D w x = op D v x := by
  have z : step s (v ++ w) = 0 := by
    unfold step at *
    rw [List.map_append,List.sum_append,e,twice]
  have h := loop D s sq comm W move P F lift central rigid (v ++ w) z x m
  unfold op at h
  rw [List.map_append,List.prod_append] at h
  calc
    _ = (op D v * op D v) (op D w x) := by rw [involution D sq comm]; rfl
    _ = op D v ((op D v * op D w) x) := rfl
    _ = _ := congrArg (op D v) h

end LieCharTwo.WordShift
