import OMAReductions.R_arxiv_2208_00577_R2_H2_R1

-- Step arxiv-2208.00577.R2.H2.R1.H1: hypothesis H1 of reduction arxiv-2208.00577.R2.H2.R1
-- Credit: @istamenkovic

/- The hook identity of Graham Hawkes, arXiv:2208.00577, §9, Remark 2.
   The proof formalizes @brennanmceachran's interval count in LTS note 2558999,
   with the arm and leg conventions of @kumagi's reduction. See also Blasiak,
   Haiman, Morse, Pun and Seelinger, arXiv:2102.07931, Definition 5.4.1. -/
open OMA.S_arxiv_2208_00577 Finset

namespace HookCount

variable {r s : ℕ}

private def before (x : Steps r s) (i : Fin s) : ℕ :=
  ∑ k : Fin s, if k < i then (x k).val else 0

private def leg (x : Steps r s) (j : Fin s) (c : ℕ) : ℕ :=
  (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card

private def upper (x : Steps r s) (i j : Fin s) : ℕ :=
  min (x i).val ((s * (heightThrough x j - before x i) - r * (j.val - i.val + 1)) / s)

private def lower (x : Steps r s) (i j : Fin s) : ℕ :=
  min (x i).val ((r * (j.val - i.val) - s * (heightThrough x j - heightThrough x i)) / s)

private def contribution (x : Steps r s) (i j : Fin s) : ℕ :=
  if 0 < i.val ∧ i ≤ j ∧ j.val + 1 < s then
    let z := scaledExcess x i j
    let prev : Fin s := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    min (if z < 0 then (x prev).val else (x i).val) (z.natAbs / s)
  else 0

private lemma through (x : Steps r s) (i : Fin s) :
    heightThrough x i = before x i + (x i).val := by
  have hi : (x i).val = ∑ k : Fin s, if k = i then (x k).val else 0 := by simp
  unfold heightThrough before
  rw [hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  split_ifs <;> omega

private lemma monotone_height (x : Steps r s) : Monotone (heightThrough x) := by
  intro i j hij
  unfold heightThrough
  apply sum_le_sum
  intro k _
  split_ifs <;> omega

/-- A cell added at step i belongs to every column from i onwards. -/
private lemma leg_eq (x : Steps r s) {i j : Fin s} (_h : i ≤ j) {c : ℕ}
    (hc : c ∈ Ico (before x i) (heightThrough x i)) :
    leg x j c = j.val - i.val := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hc
  have hset : univ.filter (fun k : Fin s => k < j ∧ c < heightThrough x k) = Ico i j := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    by_cases hik : i ≤ k
    · have hck := hhi.trans_le (monotone_height x hik)
      simp [hik, hck]
    · have hki : heightThrough x k ≤ before x i := by
        unfold heightThrough before
        apply sum_le_sum
        intro l _
        split_ifs <;> omega
      simp [hik, not_lt.mpr (hki.trans hlo)]
  unfold leg
  rw [hset, Fin.card_Ico]

/-- Consecutive height intervals partition a column, including zero-height steps. -/
private lemma split_column (x : Steps r s) (j : Fin s) (f : ℕ → ℕ) :
    (∑ c ∈ range (heightThrough x j), f c) =
      ∑ i ∈ Iic j, ∑ c ∈ Ico (before x i) (heightThrough x i), f c := by
  cases s with
  | zero => exact Fin.elim0 j
  | succ s =>
    induction j using Fin.induction with
    | zero =>
      have hI : Iic (0 : Fin (s+1)) = {0} := by
        ext k
        rw [mem_Iic, mem_singleton, Fin.le_zero_iff]
      have hb : before x 0 = 0 := by simp [before]
      rw [hI, sum_singleton, hb, range_eq_Ico]
    | succ j ih =>
      have hI : Iic j.succ = insert j.succ (Iic j.castSucc) := by
        ext k
        rw [mem_Iic, mem_insert, mem_Iic, Fin.le_def, Fin.ext_iff, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc]
        omega
      have hn : j.succ ∉ Iic j.castSucc := fun h =>
        (not_le.mpr j.castSucc_lt_succ) (mem_Iic.mp h)
      have hb : before x j.succ = heightThrough x j.castSucc := by
        unfold before heightThrough
        apply sum_congr rfl
        intro k _
        simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      have hm := monotone_height x j.castSucc_lt_succ.le
      rw [hI, sum_insert hn, ← ih, hb]
      exact (sum_range_add_sum_Ico f hm).symm.trans (add_comm _ _)

/- The two failed hook tests occupy the initial and terminal intervals of
the block, respectively. This count follows @brennanmceachran, note 2558999. -/
private lemma block (s r A B H L : ℕ) (hs : 0 < s) (hab : A ≤ B) (hbh : B ≤ H) :
    min (B-A) ((s*(H-A) - r*(L+1))/s) + min (B-A) ((r*L - s*(H-B))/s) +
      (∑ c ∈ Ico A B, if s*(H-1-c) < r*(L+1) ∧ r*L < s*(H-1-c+1) then 1 else 0) = B-A := by
  let u := (s*(H-A) - r*(L+1))/s
  let v := (r*L - s*(H-B))/s
  have left : (Ico A B).filter (fun c => r*(L+1) ≤ s*(H-1-c)) =
      Ico A (min B (A+u)) := by
    ext c
    simp only [mem_filter, mem_Ico]
    by_cases hc : A ≤ c ∧ c < B
    · have he : (c+1-A)*s + s*(H-1-c) = s*(H-A) := by
        rw [Nat.mul_comm _ s, ← Nat.mul_add, show c+1-A + (H-1-c) = H-A by omega]
      have hp : 0 < (c+1-A)*s := Nat.mul_pos (by omega) hs
      have hcut : c+1-A ≤ u ↔ (c+1-A)*s ≤ s*(H-A) - r*(L+1) :=
        Nat.le_div_iff_mul_le hs
      omega
    · omega
  have right : (Ico A B).filter (fun c => s*(H-1-c+1) ≤ r*L) =
      Ico (max A (B-v)) B := by
    ext c
    simp only [mem_filter, mem_Ico]
    by_cases hc : A ≤ c ∧ c < B
    · have he : (B-c)*s + s*(H-B) = s*(H-1-c+1) := by
        rw [Nat.mul_comm _ s, ← Nat.mul_add, show B-c + (H-B) = H-1-c+1 by omega]
      have hp : 0 < (B-c)*s := Nat.mul_pos (by omega) hs
      have hcut : B-c ≤ v ↔ (B-c)*s ≤ r*L - s*(H-B) := Nat.le_div_iff_mul_le hs
      omega
    · omega
  have cut₁ : min (B-A) u = ∑ c ∈ Ico A B, if r*(L+1) ≤ s*(H-1-c) then 1 else 0 := by
    rw [← sum_filter, left, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have len (w : ℕ) : min (B-A) w = min B (A+w) - A := by omega
    exact len u
  have cut₂ : min (B-A) v = ∑ c ∈ Ico A B, if s*(H-1-c+1) ≤ r*L then 1 else 0 := by
    rw [← sum_filter, right, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have len (w : ℕ) : min (B-A) w = B - max A (B-w) := by omega
    exact len v
  rw [cut₁, cut₂, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ Ico A B, 1 := by
      apply sum_congr rfl
      intro c hc
      simp only [Nat.mul_add, Nat.mul_one]
      split_ifs <;> omega
    _ = B-A := by simp

private def prior (i : Fin s) : Fin s := ⟨i.val - 1, by omega⟩

private lemma signed_parts (a b u v s : ℕ) :
    min (if (a : ℤ) - b < 0 then v else u) (((a : ℤ) - b).natAbs / s) =
      min u ((a-b)/s) + min v ((b-a)/s) := by
  split
  · next h =>
      have hz : a - b = 0 := by omega
      have ha : ((a : ℤ) - b).natAbs = b - a := by omega
      simp [hz, ha]
  · next h =>
      have hz : b - a = 0 := by omega
      have ha : ((a : ℤ) - b).natAbs = a - b := by omega
      simp [hz, ha]

private lemma excess_eq (x : Steps r s) {i j : Fin s} (h : i ≤ j) :
    scaledExcess x i j =
      ((s * (heightThrough x j - before x i) : ℕ) : ℤ) -
      ((r * (j.val - i.val + 1) : ℕ) : ℤ) := by
  have hsum : heightThrough x j = before x i +
      ∑ k : Fin s, if i ≤ k ∧ k ≤ j then (x k).val else 0 := by
    unfold heightThrough before
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    split_ifs <;> omega
  unfold scaledExcess
  rw [hsum, Nat.add_sub_cancel_left]
  push_cast [Int.natCast_sub (show i.val ≤ j.val from h)]
  rfl

/-- One positive excess counts upper failures of this block. One negative
excess counts lower failures of the previous block. -/
private lemma piece (x : Steps r s) {i j : Fin s}
    (hi : 0 < i.val) (h : i ≤ j) (hj : j.val+1 < s) :
    contribution x i j = upper x i j + lower x (prior i) j := by
  have ht : heightThrough x (prior i) = before x i := by
    unfold heightThrough before
    apply sum_congr rfl
    intro k _
    have e : k ≤ prior i ↔ k < i := by simp only [prior, Fin.le_def, Fin.lt_def]; omega
    simp only [e]
  have el : j.val - (prior i).val = j.val - i.val + 1 := by simp only [prior]; omega
  unfold contribution
  rw [if_pos ⟨hi, h, hj⟩, excess_eq x h]
  unfold upper lower
  rw [ht, el]
  exact signed_parts _ _ _ _ _

/-- Shift the lower failures back one block. The path bound handles the
initial block, and the last block has no lower failures. -/
private lemma column_degree (x : Steps r s) (hx : IsDyck x) (j : Fin s)
    (hj : j.val+1 < s) :
    (∑ i, contribution x i j) = ∑ i ∈ Iic j, (upper x i j + lower x i j) := by
  let I := (Iic j).filter fun i => 0 < i.val
  have cut : (∑ i ∈ I, contribution x i j) = ∑ i, contribution x i j := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact if_neg (fun h => hi (mem_filter.mpr ⟨mem_Iic.mpr h.2.1, h.1⟩))
  have pos : (∑ i ∈ I, upper x i j) = ∑ i ∈ Iic j, upper x i j := by
    apply sum_subset (filter_subset _ _)
    intro i hi hmiss
    have hz : i.val = 0 :=
      Nat.eq_zero_of_not_pos fun h => hmiss (mem_filter.mpr ⟨hi, h⟩)
    have bound : s * (heightThrough x j - before x i) ≤ r * (j.val - i.val + 1) := by
      rw [hz, Nat.sub_zero]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hx.2 j hj).le
    simp [upper, Nat.sub_eq_zero_of_le bound]
  have neg : (∑ i ∈ I, lower x (prior i) j) = ∑ i ∈ Iic j, lower x i j := by
    calc
      _ = ∑ k ∈ Iio j, lower x k j := by
        apply sum_bij (fun i _ => prior i)
        · intro i hi
          obtain ⟨ih, hp⟩ := mem_filter.mp hi
          have := mem_Iic.mp ih
          apply mem_Iio.mpr
          simp only [prior, Fin.lt_def]
          omega
        · intro a ha b hb hab
          have pa := (mem_filter.mp ha).2
          have pb := (mem_filter.mp hb).2
          have eq : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          omega
        · intro k hk
          have := mem_Iio.mp hk
          refine ⟨⟨k.val+1, by omega⟩, mem_filter.mpr ⟨mem_Iic.mpr ?_, by simp⟩, ?_⟩
          · change k.val + 1 ≤ j.val
            omega
          · apply Fin.ext
            simp [prior]
        · exact fun _ _ => rfl
      _ = _ := by
        apply sum_subset (fun i hi => mem_Iic.mpr (mem_Iio.mp hi).le)
        intro i hi hnot
        have eq := le_antisymm (mem_Iic.mp hi) (le_of_not_gt (fun lt => hnot (mem_Iio.mpr lt)))
        subst i
        simp [lower]
  rw [← cut, sum_add_distrib, ← pos, ← neg, ← sum_add_distrib]
  exact sum_congr rfl fun i hi =>
    piece x (mem_filter.mp hi).2 (mem_Iic.mp (mem_filter.mp hi).1) hj

private def goodCell (x : Steps r s) (j : Fin s) (c : ℕ) : ℕ :=
  let a := heightThrough x j - 1 - c
  let l := leg x j c
  if s * a < r * (l+1) ∧ r * l < s * (a+1) then 1 else 0

private lemma count_column (x : Steps r s) (hx : IsDyck x) (j : Fin s)
    (hj : j.val+1 < s) :
    (∑ i, contribution x i j) + (∑ c ∈ range (heightThrough x j), goodCell x j c) =
      heightThrough x j := by
  rw [column_degree x hx j hj, split_column x j (goodCell x j), ← sum_add_distrib]
  calc
    _ = ∑ i ∈ Iic j, (x i).val := by
      apply sum_congr rfl
      intro i hi
      have hij := mem_Iic.mp hi
      have hb : before x i ≤ heightThrough x i := by rw [through x i]; omega
      have width : heightThrough x i - before x i = (x i).val := by
        rw [through x i, Nat.add_sub_cancel_left]
      have h := block s r (before x i) (heightThrough x i) (heightThrough x j)
        (j.val-i.val) (by omega) hb (monotone_height x hij)
      rw [width] at h
      refine Eq.trans ?_ h
      unfold upper lower
      refine congrArg (Nat.add _) ?_
      apply sum_congr rfl
      intro c hc
      simp only [goodCell, leg_eq x hij hc]
    _ = heightThrough x j := by
      unfold heightThrough
      rw [← sum_filter]
      congr 1
      ext i
      simp

end HookCount

open HookCount in
theorem OMA.solution : OMA.R_arxiv_2208_00577_R2_H2_R1.H1 := by
  classical
  intro r s _ hs _ good x hx
  have path : IsDyck x := (mem_filter.mp hx).2
  change (∑ i, ∑ j, contribution x i j) +
    (∑ j : Fin s, if j.val+1 < s then
      ∑ c ∈ range (heightThrough x j), goodCell x j c else 0) = _
  rw [← OMA.R_arxiv_2208_00577_R2_H2_R1.weights hs x, sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val+1 < s
  · rw [if_pos hj, if_pos hj]
    exact count_column x path j hj
  · simp [hj, contribution]
