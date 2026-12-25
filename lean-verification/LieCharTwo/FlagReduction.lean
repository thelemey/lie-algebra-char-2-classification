import LieCharTwo.MatchingOrbits

namespace LieCharTwo.Matchings
open Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

variable {M B H : Matrix ι ι k} {b : ι → ℕ}

def Reach (b : ι → ℕ) (M B : Matrix ι ι k) :=
  ∃ g f : Matrix ι ι k, Upper b g ∧ Upper b f ∧ f*g = 1 ∧ B = g * M * gᵀ

omit [DecidableEq ι] in
theorem upper_mul {g f : Matrix ι ι k} (a : Upper b g) (d : Upper b f) : Upper b (g*f) := by
  intro x y h
  rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
  by_cases q : b z < b x
  · rw [a _ _ q,zero_mul]
  rw [d z y (by omega),mul_zero]

theorem follow (r : Reach b M B) (t : Reach b B H) : Reach b M H := by
  obtain ⟨g,f,a,d,e,rfl⟩ := r
  obtain ⟨v,u,h,l,j,rfl⟩ := t
  refine ⟨v*g,f*u,upper_mul h a,upper_mul d l,?_,?_⟩
  · rw [mul_assoc,← mul_assoc u,j,one_mul,e]
  simp [mul_assoc]

def shear (p q : ι) (c d : ι → k) : Matrix ι ι k :=
  1 + of (fun x y => if y = p then c x else 0) + of (fun x y => if y = q then d x else 0)

variable {p q : ι} {c d : ι → k}

theorem rows (A : Matrix ι ι k) (p q : ι) (c d : ι → k) (x y : ι) :
    (shear p q c d * A) x y = A x y + c x * A p y + d x * A q y := by
  rw [shear,add_mul,add_mul,one_mul]; simp [Matrix.mul_apply]

theorem cols (A : Matrix ι ι k) (p q : ι) (c d : ι → k) (x y : ι) :
    (A * (shear p q c d)ᵀ) x y = A x y + c y * A x p + d y * A x q := by
  change (A * (shear p q c d)ᵀ)ᵀ y x = _
  rw [transpose_mul,transpose_transpose]
  simpa using rows Aᵀ p q c d y x

variable [CharP k 2]

theorem involution (cp : c p = 0) (cq : c q = 0) (dp : d p = 0) (dq : d q = 0) :
    shear p q c d * shear p q c d = 1 := by
  ext x y
  rw [rows]; simp [shear,cp,cq,dp,dq,Matrix.one_apply]
  have t (u v w : k) : u+v+w+v+w = u := by
    rw [add_assoc (u+v+w),add_assoc u v w,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [show p = y ↔ y = p from eq_comm,show q = y ↔ y = q from eq_comm,t]

/-- Peel off a pivot pair without changing rows already isolated. -/
theorem peel (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0)
    (h : M p q ≠ 0) (a : ∀ x, M x q ≠ 0 → b x ≤ b p) (e : ∀ x, M x p ≠ 0 → b x ≤ b q) :
    ∃ B, Reach b M B ∧ (∀ x y, B x y = B y x) ∧ (∀ x, B x x = 0) ∧
      (∀ y, B p y = if y = q then 1 else 0) ∧ (∀ y, B q y = if y = p then 1 else 0) ∧
      ∀ x, M x p = 0 → M x q = 0 → ∀ y, B x y = M x y := by
  have ne : p ≠ q := by rintro rfl; exact h (z _)
  let c := fun x => if x = p then 0 else M x q / M p q
  let d := fun x => if x = q then 0 else M x p / M p q
  have cp : c p = 0 := by simp [c]
  have dp : d p = 0 := by simp [d,z]
  have cq : c q = 0 := by simp [c,z]
  have dq : d q = 0 := by simp [d]
  let g := shear p q c d
  have up : Upper b g := by
    intro x y l
    have xy : x ≠ y := by rintro rfl; omega
    have u : y = p → c x = 0 := by
      rintro rfl; have t : M x q = 0 := by by_contra v; exact (a x v).not_gt l
      simp [c,t]
    have v : y = q → d x = 0 := by
      rintro rfl; have t : M x p = 0 := by by_contra v; exact (e x v).not_gt l
      simp [d,t]
    simp [g,shear,xy]; split_ifs <;> grind
  let A := g * M * gᵀ
  have sym (x y) : A x y = A y x := by
    have mt : Mᵀ = M := by ext i j; exact s j i
    have t : Aᵀ = A := by simp [A,mt,mul_assoc]
    exact congrArg (fun B => B y x) t
  have diag (x) : A x x = 0 := by
    unfold A g
    simp only [cols,rows,z,s p x,s q x,s q p]
    have zz : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
    ring_nf; simp [zz]
  have left (y) : A p y = if y = q then M p q else 0 := by
    unfold A g
    simp only [cols,rows,cp,dp,z,zero_mul,add_zero,mul_zero]
    by_cases t : y = q
    · subst y; simp [dq]
    simp [d,t,h,s p y,CharTwo.add_self_eq_zero]
  have right (y) : A q y = if y = p then M p q else 0 := by
    unfold A g
    simp only [cols,rows,cq,dq,z,zero_mul,add_zero,mul_zero,s q p]
    by_cases t : y = p
    · subst y; simp [cp,s q p]
    simp [c,t,h,s q y,CharTwo.add_self_eq_zero]
  let w := fun x => if x = p then (M p q)⁻¹ else 1
  have aux (w : ι → k) : Upper b (diagonal w) := by
    intro x y l; exact diagonal_apply_ne _ (by rintro rfl; omega)
  let D := diagonal w
  let B := D * A * Dᵀ
  have f (x y) : B x y = w x * A x y * w y := by simp [B,D,mul_diagonal,diagonal_mul]
  have re : Reach b A B := by
    refine ⟨D,diagonal (fun x => (w x)⁻¹),aux _,aux _,?_,rfl⟩
    rw [show D = diagonal w from rfl,diagonal_mul_diagonal]
    exact (congrArg diagonal (show (fun i => (w i)⁻¹*w i) = (fun _ => 1) by
      funext i; by_cases q0 : i = p <;> simp [w,h,q0])).trans diagonal_one
  refine ⟨B,follow ⟨g,g,up,up,involution cp cq dp dq,rfl⟩ re,?_,?_,?_,?_,?_⟩
  · intro x y; rw [f,f,sym x y]; ring
  · intro x; simp [f,diag]
  · intro y; by_cases l : y = q
    · subst y; simp [f,left,w,h,ne.symm]
    simp [f,left,l]
  · intro y; by_cases l : y = p
    · subst y; simp [f,right,w,h,ne.symm]
    simp [f,right,l]
  intro x xp xq y
  have nx : x ≠ p := by rintro rfl; contradiction
  have cx : c x = 0 := by simp [c,xq]
  have dx : d x = 0 := by simp [d,xp]
  rw [f]; simp only [A,g,cols,rows,cx,dx,zero_mul,add_zero,xp,xq,mul_zero]
  by_cases t : y = p
  · subst y; simp [xp]
  simp [w,nx,t]

/-- The transformation fixes all previously finished rows. -/
def Done (S : Finset ι) (M : Matrix ι ι k) := ∀ x ∉ S, ∀ y, M x y ≠ 0 →
  y ∉ S ∧ M x y = 1 ∧ ∀ z, M x z ≠ 0 → y = z

/-- Reduction is valid for any finite block order, with singular forms allowed. -/
theorem reduce (b : ι → ℕ) (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0) :
    ∃ B, Reach b M B ∧ Partial B ∧ (∀ x y, B x y = B y x) ∧ ∀ x, B x x = 0 := by
  classical
  suffices go : ∀ S : Finset ι, Done S M → ∃ B, Reach b M B ∧ Partial B ∧
      (∀ x y, B x y = B y x) ∧ ∀ x, B x x = 0 from go Finset.univ (by simp [Done])
  intro S
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    intro ok
    have bound (x y) (hy : y ∈ S) (h : M x y ≠ 0) : x ∈ S := by
      by_contra t; exact (ok x t y h).1 hy
    let T := (S ×ˢ S).filter fun r => M r.1 r.2 ≠ 0
    by_cases has : T.Nonempty
    · obtain ⟨⟨p,q⟩,m,l⟩ := Finset.exists_max_image T (fun r => b r.1 + b r.2) has
      obtain ⟨⟨hp,hq⟩,h⟩ := (show (p ∈ S ∧ q ∈ S) ∧ M p q ≠ 0 by simpa [T] using m)
      have a (x) (g : M x q ≠ 0) : b x ≤ b p := by
        have t := l (x,q) (by simp [T,bound _ _ hq g,hq,g])
        exact Nat.le_of_add_le_add_right t
      have d (x) (g : M x p ≠ 0) : b x ≤ b q := by
        have t := l (p,x) (by simp [T,bound _ _ hp g,hp,s p x,g])
        exact Nat.le_of_add_le_add_left t
      obtain ⟨A,r,u,v,e,f,o⟩ := peel s z h a d
      let R := (S.erase p).erase q
      have sub : R ⊂ S := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hp)
      have complete : Done R A := by
        intro x hx y g
        by_cases xp : x = p
        · subst x; rw [e] at g; have l : y = q := by by_contra t; simp [t] at g
          subst y; simp [R,e]
        by_cases xq : x = q
        · subst x; rw [f] at g; have l : y = p := by by_contra t; simp [t] at g
          subst y; simp [R,f]
        have old : x ∉ S := by simpa [R,xp,xq] using hx
        have row := o x (by by_contra t; exact old (bound _ _ hp t))
          (by by_contra t; exact old (bound _ _ hq t))
        rw [row] at g
        obtain ⟨y0,y1,y2⟩ := ok x old y g
        exact ⟨fun hy => y0 (sub.1 hy),(row y).trans y1,fun i t => y2 i (by rwa [← row])⟩
      obtain ⟨B,r',hB⟩ := ih R sub u v complete
      exact ⟨B,follow r r',hB⟩
    have idup : Upper b (1 : Matrix ι ι k) := fun x y l => Matrix.one_apply_ne (by rintro rfl; omega)
    refine ⟨M,⟨1,1,idup,idup,by simp,by simp⟩,?_,s,z⟩
    have outside (x y) (h : M x y ≠ 0) : x ∉ S := fun hx =>
      has ⟨(x,y),by simp [T,hx,bound y x hx (by rwa [s]),h]⟩
    intro x y h
    have g : M y x ≠ 0 := by rwa [s]
    exact ⟨(ok x (outside x y h) y h).2.1,(ok x (outside x y h) y h).2.2,
      fun w t => (ok y (outside y x g) x g).2.2 w (by rwa [s])⟩

omit [CharP k 2] in
theorem reverse (h : Reach b M B) : Reach b B M := by
  obtain ⟨g,f,a,d,e,rfl⟩ := h
  refine ⟨f,g,d,a,mul_eq_one_comm.mp e,?_⟩
  simp [← mul_assoc,e,mul_assoc M,← transpose_mul]

omit [CharP k 2] in
theorem scaled (h : Reach b M B) (c : k) : Reach b (c • M) (c • B) := by
  obtain ⟨g,f,a,d,e,rfl⟩ := h
  exact ⟨g,f,a,d,e,by rw [mul_smul_comm,smul_mul_assoc]⟩

omit [CharP k 2] in
theorem equal_ranks (h : Reach b M B) (i j : ℕ) : (cut b B i j).rank = (cut b M i j).rank := by
  obtain ⟨g,f,a,d,e,rfl⟩ := h
  simpa using ranks a d e (one_ne_zero : (1:k) ≠ 0) M i j

/-- The suffix rank array classifies all alternating matrices, up to scale and flag congruence. -/
theorem complete [LinearOrder ι] (s : ∀ x y, M x y = M y x) (z : ∀ x, M x x = 0)
    (t : ∀ x y, H x y = H y x) (w : ∀ x, H x x = 0) :
    (∃ c : k, c ≠ 0 ∧ Reach b (c • M) H) ↔
    ∀ i j, (cut b M i j).rank = (cut b H i j).rank := by
  classical
  constructor
  · rintro ⟨c,h,g,f,a,d,e,rfl⟩ i j
    rw [mul_smul_comm,smul_mul_assoc,ranks a d e h]
  intro eq
  obtain ⟨X,r,a,u,v⟩ := reduce b s z
  obtain ⟨Y,l,d,g,h⟩ := reduce b t w
  have p (i j) : (cut b X i j).rank = (cut b Y i j).rank := by
    rw [equal_ranks r,equal_ranks l,eq]
  have q (i j) (_ : i ≤ j) : pairs b X i j = pairs b Y i j := by
    have x := difference a b i j
    have y := difference d b i j
    simp only [p] at x
    have e : entries b X i j = entries b Y i j := by omega
    by_cases m : i = j
    · subst j; rw [diagonal_pairs u v,diagonal_pairs g h] at e; omega
    simp [pairs,m,e]
  obtain ⟨U,V,c,i,j,m,n,k0⟩ := (orbit_iff a u v d g h).mpr q
  have join : Reach b (c • X) Y := by
    refine ⟨U,V,i,j,?_,by rw [k0,mul_smul_comm,smul_mul_assoc]⟩
    convert m using 1; congr 3; exact Subsingleton.elim _ _
  exact ⟨c,n,follow (follow (scaled r c) join) (reverse l)⟩

end LieCharTwo.Matchings
