import LieCharTwo.SemiProfiles

namespace LieCharTwo.SemiCounts

/-- Nondecreasing positive lengths and their increments above the initial floor. -/
abbrev Partition (s m : ℕ) := {l : List ℕ // l.length = s ∧ (1::l).IsChain (· ≤ ·) ∧ l.sum = m}

def steps (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => (x-a) :: steps x l

def stairs (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => (a+x) :: stairs (a+x) l

def mass : List ℕ → ℕ
  | [] => 0
  | x :: l => (l.length+1)*x + mass l

theorem decode (a : ℕ) (l : List ℕ) :
    (a :: stairs a l).IsChain (· ≤ ·) ∧ steps a (stairs a l) = l ∧
    (stairs a l).length = l.length ∧ (stairs a l).sum = mass l + l.length*a := by
  induction l generalizing a with
  | nil => simp [stairs,steps,mass]
  | cons x l ih =>
    obtain ⟨p,q,r,t⟩ := ih (a+x)
    simp [stairs,List.isChain_cons_cons,steps,mass,p,q,r,t]; ring

theorem encode (a : ℕ) (l : List ℕ) (h : (a::l).IsChain (· ≤ ·)) : stairs a (steps a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨u,v⟩ := List.isChain_cons_cons.mp h
    simp [steps,stairs,Nat.add_sub_of_le u,ih x v]

abbrev Gap (n m : ℕ) := {l : List ℕ // l.length = n ∧ mass l = m}

def gaps (s m : ℕ) (h : s ≤ m) : Partition s m ≃ Gap s (m-s) where
  toFun l := ⟨steps 1 l.val,by
    obtain ⟨p,q,r,t⟩ := decode 1 (steps 1 l.val)
    rw [encode _ _ l.property.2.1,l.property.1] at r
    rw [encode _ _ l.property.2.1,l.property.2.2,mul_one] at t
    exact ⟨r.symm,by omega⟩⟩
  invFun l := ⟨stairs 1 l.val,by
    obtain ⟨p,_,r,t⟩ := decode 1 l.val
    rw [mul_one,l.property.1,l.property.2] at t
    exact ⟨r.trans l.property.1,p,by omega⟩⟩
  left_inv l := Subtype.ext (encode _ _ l.property.2.1)
  right_inv l := Subtype.ext (decode 1 l.val).2.1

/-- The first increment records the number of copies of the part n+1. -/
abbrev Tail (n m : ℕ) := Σ i : Fin (m/(n+1)+1), Gap n (m-(n+1)*i.val)

def prepend (n m : ℕ) (u : Tail n m) : Gap (n+1) m := by
  refine ⟨u.1.val :: u.2.val,by simp [u.2.property.1],?_⟩
  have t := (Nat.le_div_iff_mul_le (by omega : 0 < n+1)).mp (Nat.le_of_lt_succ u.1.isLt)
  rw [mass,u.2.property.1,u.2.property.2,Nat.mul_comm u.1.val (n+1) |>.symm,Nat.add_sub_of_le t]

theorem bijective (n m : ℕ) : Function.Bijective (prepend n m) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have g : i.val :: x.val = j.val :: y.val := congrArg Subtype.val h
    obtain ⟨e,r⟩ := List.cons.inj g
    have : i = j := Fin.ext e
    subst j; rw [show x = y from Subtype.ext r]
  · rintro ⟨l,r,t⟩
    cases l with
    | nil => simp at r
    | cons i l =>
      simp only [List.length_cons,Nat.succ.injEq] at r
      rw [mass,r] at t
      have g : i < m/(n+1)+1 := by
        apply Nat.lt_succ_of_le
        rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]; omega
      exact ⟨⟨⟨i,g⟩,⟨l,r,by change mass l = m-(n+1)*i; omega⟩⟩,rfl⟩

instance gapFinite (n m : ℕ) : Finite (Gap n m) := by
  induction n generalizing m with
  | zero =>
    apply Finite.of_injective (fun _ => ())
    intro x y _; apply Subtype.ext
    exact (List.length_eq_zero_iff.mp x.property.1).trans (List.length_eq_zero_iff.mp y.property.1).symm
  | succ n ih =>
    have : ∀ i : Fin (m/(n+1)+1), Finite (Gap n (m-(n+1)*i.val)) := fun i => ih _
    exact Finite.of_surjective _ (bijective n m).2

/-- Store the current multiplicities newest first. -/
def bump : List ℕ → List ℕ
  | [] => [1]
  | c::l => (c+1)::l

def next (b : List ℕ) (i : ℕ) := if i = 0 then bump b else 1::b

def runs (b : List ℕ) (l : List ℕ) := l.foldl next b

def blocks (l : List ℕ) := (runs [] (steps 1 l)).reverse

variable (W : List ℕ → Type)

abbrev Label (s m : ℕ) := Σ l : Partition s m, W (blocks l.val)
abbrev Paths (b : List ℕ) (s m : ℕ) := Σ l : Gap s m, W (runs b l.val).reverse

theorem label_card (s m : ℕ) : Nat.card (Label W s m) =
    if s ≤ m then Nat.card (Paths W [] s (m-s)) else 0 := by
  split
  · rename_i h; exact Nat.card_congr (Equiv.sigmaCongr (gaps s m h) (fun _ => Equiv.refl _))
  · rename_i h
    have : IsEmpty (Label W s m) := ⟨by
      rintro ⟨⟨l,d,t,u⟩,_⟩
      obtain ⟨_,_,r,v⟩ := decode 1 (steps 1 l)
      rw [encode _ _ t,d] at r
      rw [encode _ _ t,u,mul_one] at v
      omega⟩
    simp

theorem paths_zero (b : List ℕ) (m : ℕ) :
    Nat.card (Paths W b 0 m) = if m = 0 then Nat.card (W b.reverse) else 0 := by
  split
  · subst m
    let g : Unique (Gap 0 0) := ⟨⟨⟨[],rfl,rfl⟩⟩,fun l =>
      Subtype.ext (List.length_eq_zero_iff.mp l.property.1)⟩
    exact Nat.card_congr (Equiv.uniqueSigma (fun l : Gap 0 0 => W (runs b l.val).reverse))
  · rename_i h
    have : IsEmpty (Paths W b 0 m) := ⟨by
      rintro ⟨⟨l,d,t⟩,_⟩; rw [List.length_eq_zero_iff.mp d,mass] at t; exact h t.symm⟩
    simp

variable [∀ b, Finite (W b)]

theorem paths_succ (b : List ℕ) (n m : ℕ) : Nat.card (Paths W b (n+1) m) =
    ∑ i ∈ Finset.range (m/(n+1)+1), Nat.card (Paths W (next b i) n (m-(n+1)*i)) := by
  let e : (Σ i : Fin (m/(n+1)+1), Paths W (next b i) n (m-(n+1)*i.val)) ≃ Paths W b (n+1) m :=
    (Equiv.sigmaAssoc (fun (i : Fin (m/(n+1)+1)) (l : Gap n (m-(n+1)*i.val)) =>
      W (runs (next b i) l.val).reverse)).symm.trans
        (Equiv.sigmaCongr (Equiv.ofBijective _ (bijective n m)) (fun _ => Equiv.refl _))
  rw [← Nat.card_congr e,Nat.card_sigma,Finset.sum_range]

/-- Coefficient evaluator, independent of the particular choice of markings. -/
def walk (w : List ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0,b,m => if m = 0 then w b.reverse else 0
  | n+1,b,m => ((List.range (m/(n+1)+1)).map fun i => walk w n (next b i) (m-(n+1)*i)).sum

def shifted (s : ℕ) (f : ℕ → ℕ) (m : ℕ) := if s ≤ m then f (m-s) else 0

def count (w : List ℕ → ℕ) (s : ℕ) := shifted s (walk w s [])

theorem count_labels (w : List ℕ → ℕ) (h : ∀ b, Nat.card (W b) = w b) (s m : ℕ) :
    Nat.card (Label W s m) = count w s m := by
  have t (n : ℕ) (b : List ℕ) (l : ℕ) : Nat.card (Paths W b n l) = walk w n b l := by
    induction n generalizing b l with
    | zero => rw [paths_zero,h,walk]
    | succ n ih => rw [paths_succ,walk,← sum_range,Finset.sum_range]; simp only [ih]
  rw [label_card,count,shifted,t]

instance partitionFinite (s m : ℕ) : Finite (Partition s m) := by
  by_cases h : s ≤ m
  · exact Finite.of_injective _ (gaps _ _ h).injective
  have : IsEmpty (Partition s m) := ⟨by
    rintro ⟨l,d,t,u⟩
    obtain ⟨_,_,r,v⟩ := decode 1 (steps 1 l)
    rw [encode _ _ t,d] at r
    rw [encode _ _ t,u,mul_one] at v
    omega⟩
  infer_instance

abbrev Marked (s m : ℕ) := Label (fun b => Fin b.length) s m
abbrev Line (s m : ℕ) := Label (Decoration s) s m

/-- The four disjoint families in note 185 and the residual flags of note 200. -/
abbrev Boundary (m : ℕ) := Marked 1 m ⊕ Marked 2 m ⊕ Marked 2 m ⊕ Marked 3 m
abbrev All (m : ℕ) := Boundary m ⊕ Line 3 m ⊕ Line 4 m ⊕ Line 5 m ⊕ Line 6 m

theorem marked_card (s m : ℕ) : Nat.card (Marked s m) = count List.length s m :=
  count_labels (fun b => Fin b.length) _ (by simp) _ _

theorem line_card (s m : ℕ) : Nat.card (Line s m) = count (weight s) s m :=
  count_labels (Decoration s) _ (weight_card s) _ _

def boundary (m : ℕ) := count List.length 1 m + (count List.length 2 m +
  (count List.length 2 m + count List.length 3 m))

def total (m : ℕ) := boundary m + (count (weight 3) 3 m + (count (weight 4) 4 m +
  (count (weight 5) 5 m + count (weight 6) 6 m)))

theorem total_card (m : ℕ) : Nat.card (All m) = total m := by
  simp only [All,Boundary,Nat.card_sum,marked_card,line_card,total,boundary]

set_option maxHeartbeats 4000000 in
theorem table : [3,4,5,6,7,8,9,10].map (fun m => Nat.card (All m)) =
    [9,19,38,67,113,179,275,406] := by
  simp only [total_card]
  decide +kernel

end LieCharTwo.SemiCounts
