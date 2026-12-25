import LieCharTwo.SemiFormula

namespace LieCharTwo.SemiCounts

/-- Marked length and exactly k pairs. -/
abbrev Fixed (k : ℕ) (b : List ℕ) := Σ j : Fin b.length, Admissible k (splitBlock b j)

def fixedWeight (k : ℕ) (b : List ℕ) :=
  ((List.range b.length).map fun j => number k (splitBlock b j)).sum

theorem fixed_card (k : ℕ) (b : List ℕ) : Nat.card (Fixed k b) = fixedWeight k b := by
  simp only [Fixed,Nat.card_sigma,profile_card,fixedWeight,← sum_range]

def special (l : List ℕ) (u : Fixed 1 (blocks l)) :=
  l.take 2 = [1,1] ∧ u.1.val = 0 ∧ u.2.val = {(0,1)}

abbrev Kept (l : List ℕ) := {u : Fixed 1 (blocks l) // ¬special l u}

theorem special_unique (l : List ℕ) (u v : Fixed 1 (blocks l))
    (hu : special l u) (hv : special l v) : u = v := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,q⟩ := v
  have e : i = j := Fin.ext (hu.2.1.trans hv.2.1.symm)
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (hu.2.2.trans hv.2.2.symm))

theorem special_ok (l : List ℕ) (hl : l.length ≤ 4) (h : l.take 2 = [1,1]) :
    let b := blocks l
    0 < b.length ∧ Fits 1 (slots (splitBlock b 0)) (cells (splitBlock b 0).length) {(0,1)} := by
  obtain _|⟨a,_|⟨b,t⟩⟩ := l
  · simp at h
  · simp at h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  match t with
  | _::_::_::_ => simp at hl; omega
  | [x,y] | [x] | [] =>
    simp only [blocks,runs,steps,List.foldl_cons,List.foldl_nil,next,← enum_spec]
    split_ifs <;> decide +kernel

theorem special_card (l : List ℕ) (hl : l.length ≤ 4) :
    Nat.card {u // special l u} = if l.take 2 = [1,1] then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨d,r⟩ := special_ok l hl h
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext (special_unique l _ _ x.property y.property)⟩,
        ⟨⟨⟨⟨0,d⟩,⟨_,r⟩⟩,h,rfl,rfl⟩⟩⟩
  · rename_i h
    have : IsEmpty {u // special l u} := ⟨fun u => h u.property.1⟩
    simp

theorem kept_card (l : List ℕ) (hl : l.length ≤ 4) :
    (if l.take 2 = [1,1] then 1 else 0) + Nat.card (Kept l) = fixedWeight 1 (blocks l) := by
  classical
  rw [← special_card l hl,← fixed_card,Kept,← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (special l))

def d3Weight (l : List ℕ) := (blocks l).length^2 + ((blocks l).filter (2 ≤ ·)).length -
  (if l.take 2 = [1,1] then 1 else 0)

theorem d3_local (l : List ℕ) (hl : l.length = 3) : Nat.card (Kept l) = d3Weight l := by
  have t := kept_card l (by omega)
  have he : fixedWeight 1 (blocks l) = (blocks l).length^2 + ((blocks l).filter (2 ≤ ·)).length := by
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    simp only [blocks,runs,steps,List.foldl_cons,List.foldl_nil,next]
    split_ifs <;> decide +kernel
  rw [he] at t
  unfold d3Weight
  omega

abbrev Remaining (s m : ℕ) := Σ l : Partition s m, Kept l.val
abbrev DoubleOne (s m : ℕ) := {l : Partition s m // l.val.take 2 = [1,1]}

theorem d3_formula (m : ℕ) [Fintype (Partition 3 m)] :
    Nat.card (Remaining 3 m) = ∑ l : Partition 3 m, d3Weight l.val := by
  rw [Remaining,Nat.card_sigma]
  exact Finset.sum_congr rfl fun l _ => d3_local l.val l.property.1

def insertOnes (s m : ℕ) (l : Partition s m) : DoubleOne (s+2) (m+2) := by
  refine ⟨⟨1::1::l.val,by simp [l.property.1],?_,?_⟩,rfl⟩
  · simp [List.isChain_cons_cons,l.property.2.1]
  · simp [l.property.2.2]; omega

theorem double_card (s m : ℕ) :
    Nat.card (DoubleOne (s+2) (m+2)) = Nat.card (Partition s m) := by
  symm
  apply Nat.card_congr (Equiv.ofBijective (insertOnes s m) ?_)
  constructor
  · intro l t h
    have g : 1::1::l.val = 1::1::t.val := congrArg (fun u => u.val.val) h
    exact Subtype.ext (by simpa using g)
  · rintro ⟨⟨l,d,p,r⟩,h⟩
    change l.take 2 = [1,1] at h
    obtain _|⟨a,_|⟨b,t⟩⟩ := l
    · simp at h
    · simp at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp [List.isChain_cons_cons] at d p r
    exact ⟨⟨t,d,p,by omega⟩,rfl⟩

theorem remaining_card {s : ℕ} (hs : s ≤ 4) (m : ℕ) :
    Nat.card (DoubleOne s m) + Nat.card (Remaining s m) = count (fixedWeight 1) s m := by
  classical
  let _ := Fintype.ofFinite (Partition s m)
  rw [← count_labels (Fixed 1) _ (fixed_card 1),Label,Remaining,DoubleOne,
    Nat.card_sigma,Nat.card_sigma,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have b (p : Partition s m → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = ∑ l, if p l then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [b,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    rw [fixed_card]; exact kept_card _ (l.property.1.trans_le hs)

open PowerSeries
open Series (gen)

theorem unmarked (s m : ℕ) : Nat.card (Partition s m) = count (fun _ => 1) s m := by
  rw [← count_labels (fun _ => Unit) _ (by simp)]
  exact Nat.card_congr ⟨fun l => ⟨l,()⟩,Sigma.fst,fun _ => rfl,fun _ => rfl⟩

theorem unmarked_one : count (fun _ => 1) 1 = tailOne 1 := by
  apply unique_series (s := 1)
  rw [count_series,show vector (fun _ => 1) 1 [] = [1,0] by decide +kernel]
  rw [den,den,one_mul,tail_series]
  simp [readPoly]

theorem unmarked_two : count (fun _ => 1) 2 = fun m => m/2 := by
  have t : gen (fun m => m/2) * (1-X^2) = gen (tailOne 2) := by
    ext m
    rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
    simp only [gen,coeff_mk,tailOne]
    split_ifs <;> omega
  apply unique_series (s := 2)
  rw [count_series,show vector (fun _ => 1) 2 [] = [1,0,0,0] by decide +kernel]
  rw [den,den,den,one_mul,mul_comm (1-X^1),← mul_assoc,t,tail_series]
  simp [readPoly]

theorem excluded {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (DoubleOne 3 m) = 1 ∧ Nat.card (DoubleOne 4 m) = (m-2)/2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  rw [double_card 1,double_card 2,unmarked,unmarked,unmarked_one,unmarked_two]
  simp [tailOne,show 1 ≤ n by omega]

theorem pair_split (s m : ℕ) (h : quota s = 2) :
    Nat.card (Line s m) = count (fixedWeight (s-3)) s m + count (fixedWeight (s-3+1)) s m := by
  let _ := Fintype.ofFinite (Partition s m)
  rw [← count_labels (Fixed _) _ (fixed_card _),← count_labels (Fixed _) _ (fixed_card _)]
  simp only [Line,Label,Nat.card_sigma,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  rw [h,Fin.sum_univ_two]
  rfl

theorem empty_pairs (s m : ℕ) : count (fixedWeight 0) s m = count List.length s m := by
  have t : fixedWeight 0 = List.length := by
    funext b
    simp [fixedWeight,number,enum]
  rw [t]

/-- The seven disjoint contributions of 201 §2, in table order. -/
noncomputable def columns (m : ℕ) :=
  [Nat.card (Boundary m),
   Nat.card (Marked 3 m) + Nat.card (DoubleOne 3 m) + Nat.card (DoubleOne 4 m),
   Nat.card (Remaining 3 m),Nat.card (Remaining 4 m),Nat.card (Label (Fixed 2) 4 m),
   Nat.card (Line 5 m),Nat.card (Line 6 m)]

theorem columns_total (m : ℕ) : (columns m).sum = Nat.card (All m) := by
  have t := pair_split 3 m rfl
  have u := pair_split 4 m rfl
  change Nat.card (Line 3 m) = count (fixedWeight 0) 3 m + count (fixedWeight 1) 3 m at t
  change Nat.card (Line 4 m) = count (fixedWeight 1) 4 m + count (fixedWeight 2) 4 m at u
  rw [empty_pairs] at t
  simp only [All,columns,Nat.card_sum,t,u,marked_card]
  rw [count_labels _ _ (fixed_card 2)]
  simp only [List.sum_cons,List.sum_nil]
  have t3 := remaining_card (s := 3) (by decide) m
  have t4 := remaining_card (s := 4) (by decide) m
  omega

theorem columns_eq {m : ℕ} (hm : 3 ≤ m) : columns m =
    [boundary m,quarter m + 1 + (m-2)/2,
     count (fixedWeight 1) 3 m - 1,count (fixedWeight 1) 4 m - (m-2)/2,
     count (fixedWeight 2) 4 m,count (weight 5) 5 m,count (weight 6) 6 m] := by
  obtain ⟨x,y⟩ := excluded hm
  have t := remaining_card (s := 3) (by decide) m
  have u := remaining_card (s := 4) (by decide) m
  have b : Nat.card (Boundary m) = boundary m := by
    simp only [Boundary,Nat.card_sum,marked_card,boundary]
  rw [columns,b,marked_card,three_count,x,y,count_labels _ _ (fixed_card 2),line_card,line_card]
  rw [← t,← u,x,y,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

set_option maxHeartbeats 6000000 in
theorem full_table : [3,4,5,6,7,8,9,10].map columns =
    [[6,2,1,0,0,0,0],[9,4,4,1,1,0,0],[13,6,9,5,3,2,0],[17,9,15,12,7,6,1],
     [22,12,23,24,13,16,3],[27,16,32,41,22,33,8],[33,20,43,65,34,63,17],
     [39,25,55,96,50,107,34]] := by
  simp only [List.map_cons,List.map_nil]
  rw [columns_eq (m := 3) (by decide)]
  rw [columns_eq (m := 4) (by decide)]
  rw [columns_eq (m := 5) (by decide)]
  rw [columns_eq (m := 6) (by decide)]
  rw [columns_eq (m := 7) (by decide)]
  rw [columns_eq (m := 8) (by decide)]
  rw [columns_eq (m := 9) (by decide)]
  rw [columns_eq (m := 10) (by decide)]
  decide +kernel

end LieCharTwo.SemiCounts
