import Mathlib

namespace LieCharTwo.FanoDirections

variable {k : Type*} [Field k]

/-- Two descriptions of the line indexed by i+j force the same cross evaluation. -/
theorem cross {A B X Y u : k} (a : A ≠ 0) (b : B ≠ 0) (ab : A+B ≠ 0)
    (e : u*(A*Y+B*X) = (A+B)*X*Y)
    (f : (u+(A+B))*(A*(Y+(A+B))+B*(X+(A+B))) = (A+B)*(X+(A+B))*(Y+(A+B))) :
    X = Y := by
  have t : u*(A+B) = A*X+B*Y := by
    apply mul_left_cancel₀ ab
    linear_combination f - e
  have g : A*B*(X-Y)^2 = 0 := by linear_combination (A+B)*e - (A*Y+B*X)*t
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (mul_ne_zero a b)))

variable [CharP k 2]

/-- The three plane shifts are incompatible with distinct labels. Coordinates are
normalized by b(h_a) = a(h_b) = 1, with x = c(h_a) and y = c(h_b) = b(h_c). -/
theorem shifts {x y r s w : k} (nx : x ≠ 0) (ny : y ≠ 0) (line : 1+x+y ≠ 0)
    (nr : r ≠ 0) (ns : s ≠ 0) (nw : w ≠ 0)
    (e : r-x = s-y) (f : 1/r-1/x = w-y/x) (g : 1/s-1/y = 1/w-x/y) : r = x := by
  have p : w*(x*r) = y*r + x - r := by
    field_simp at f
    linear_combination -f
  have q : y*s = w*(x*s + y - s) := by
    field_simp at g
    linear_combination -g
  have t : (y*r+x-r)*(x*s+y-s) = (x*r)*(y*s) := by rw [← p,q]; ring
  have h : s = y+(r-x) := by linear_combination -e
  rw [h] at t
  have two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have z : (1+x+y)*(r-x)^2 = 0 := by
    linear_combination t + ((x+y)*(r-x)^2+x*y*(r-x))*two
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left line))

abbrev I := Fin 3 → ZMod 2

def a : I := ![1,0,0]
def b : I := ![0,1,0]
def c : I := ![0,0,1]

/-- Evaluation j(h_i) of chosen zero directions, normalized at a and b. -/
structure Lines (h : I → I → k) : Prop where
  add : ∀ i j l, h i (j+l) = h i j + h i l
  diag : ∀ i, h i i = 0
  nz : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → h i j ≠ 0
  base : ∀ i, h i a = h a i
  unit : h a b = 1
  plane : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ l,
    h i l / h i j + h j l / h j i = h (i+j) l / h (i+j) i

variable {h : I → I → k}

omit [CharP k 2] in
theorem through (p : Lines h) {i : I} (hi : i ≠ 0) (ne : a ≠ i) (j : I) :
    h (a+i) j = h a j + h i j := by
  have t := p.plane a i (by decide) hi ne j
  rw [p.base i,p.base (a+i),p.add,p.diag,zero_add,← add_div] at t
  exact (div_left_inj₀ (p.nz a i (by decide) hi ne)).mp t.symm

omit [CharP k 2] in
theorem symmetric (p : Lines h) : h b c = h c b := by
  have add := p.nz a (b+c) (by decide) (by decide) (by decide)
  rw [p.add] at add
  apply cross (u := h (b+c) b) (p.nz a b (by decide) (by decide) (by decide))
    (p.nz a c (by decide) (by decide) (by decide)) add
  · have e := p.plane b c (by decide) (by decide) (by decide) a
    rw [p.base b,p.base c,p.base (b+c),p.add] at e
    have g := p.nz b c (by decide) (by decide) (by decide)
    have f := p.nz c b (by decide) (by decide) (by decide)
    have t := p.nz (b+c) b (by decide) (by decide) (by decide)
    field_simp at e
    linear_combination e
  · have e := p.plane (a+b) (a+c) (by decide) (by decide) (by decide) a
    have x : h (a+b) (a+c) = h b c+(h a b+h a c) := by
      rw [through p (by decide : b ≠ 0) (by decide),p.add,p.add,p.diag,p.base b]; ring
    have y : h (a+c) (a+b) = h c b+(h a b+h a c) := by
      rw [through p (by decide : c ≠ 0) (by decide),p.add,p.add,p.diag,p.base c]; ring
    have z : h (b+c) (a+b) = h (b+c) b+(h a b+h a c) := by
      rw [p.add,p.base (b+c),p.add,add_comm]
    have g := p.nz (a+b) (a+c) (by decide) (by decide) (by decide)
    have f := p.nz (a+c) (a+b) (by decide) (by decide) (by decide)
    have t := p.nz (b+c) (a+b) (by decide) (by decide) (by decide)
    rw [show (a+b)+(a+c) = b+c by decide,p.base (a+b),p.base (a+c),
      p.base (b+c),p.add a a b,p.add a a c,p.add a b c,p.diag,zero_add,zero_add] at e
    field_simp at e
    rw [x,y,z] at e
    linear_combination e

/-- Use only the three shifts on the faces of the chosen basis. -/
theorem unique (p : Lines h) (v : I → I → k)
    (nz : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → v i j ≠ 0)
    (eq : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ l,
      v i l / v i j - h i l / h i j = v j l / v j i - h j l / h j i) :
    v a c / v a b = h a c / h a b := by
  have nn (i j : I) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) := nz i j hi hj ne
  have line := p.nz (a+b) (a+c) (by decide) (by decide) (by decide)
  rw [through p (by decide : b ≠ 0) (by decide),p.add,p.add,p.diag,p.base b,p.unit,zero_add,
    ← add_assoc,add_comm (h a c)] at line
  have e := eq a b (by decide) (by decide) (by decide) c
  have f := eq a c (by decide) (by decide) (by decide) b
  have g := eq b c (by decide) (by decide) (by decide) a
  rw [p.base b,p.unit,div_one,div_one] at e
  rw [p.base c,← symmetric p,p.unit] at f
  rw [p.base b,p.base c,← symmetric p,p.unit] at g
  rw [p.unit,div_one]
  apply shifts (s := v b c / v b a) (w := v c b / v c a)
    (p.nz a c (by decide) (by decide) (by decide))
    (p.nz b c (by decide) (by decide) (by decide)) line _ _ _ e
  · simpa only [one_div,inv_div] using f
  · simpa only [one_div,inv_div] using g
  all_goals apply div_ne_zero <;> apply nn <;> decide

end LieCharTwo.FanoDirections
