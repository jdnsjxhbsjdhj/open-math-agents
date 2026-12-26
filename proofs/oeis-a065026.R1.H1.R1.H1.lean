import OMAReductions.R_oeis_a065026_R1_H1_R1

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a065026.R1.lean (via LTS Wiki)
-- Credit: @tarnhold

/-!
The structural lemmas for the candidate in R1 are private, so the needed
part is reproduced below. The new finite certificate bounds every putative
product by multiplying all the preceding divisors of the candidate. This
requires quadratically many remainder tests instead of subset enumeration.
It certifies both parities, which allows induction on the actual greedy list.
-/

namespace A065026Finite

open OMA.S_oeis_a065026

private def bQuad : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (578, 628, 1340, 1876)
  | k + 1 =>
    let q := bQuad k
    let x2 := q.2.1
    let x3 := q.2.2.1
    let x4 := q.2.2.2
    let x5 := x4 + x3 + 2 * x2
    (x3, x4, x5, x5 + 2 * x2)

private def bSeq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then 2
  else if n = 3 then 4
  else if n = 4 then 9
  else if n = 5 then 17
  else if n = 6 then 25
  else if n = 7 then 59
  else if n = 8 then 67
  else if n = 9 then 176
  else if n = 10 then 226
  else if n % 2 = 1 then (bQuad ((n - 11) / 2)).1
  else (bQuad ((n - 12) / 2)).2.1

private lemma bQuad_shift (k : ℕ) :
    (bQuad k).2.2.1 = (bQuad (k + 1)).1 ∧
    (bQuad k).2.2.2 = (bQuad (k + 1)).2.1 := by
  simp [bQuad]

private lemma bSeq_odd_tail (k : ℕ) : bSeq (2 * k + 11) = (bQuad k).1 := by
  unfold bSeq
  have h1 : 2 * k + 11 > 10 := by omega
  simp only [show 2 * k + 11 ≠ 0 by omega, show 2 * k + 11 ≠ 1 by omega,
    show 2 * k + 11 ≠ 2 by omega, show 2 * k + 11 ≠ 3 by omega,
    show 2 * k + 11 ≠ 4 by omega, show 2 * k + 11 ≠ 5 by omega,
    show 2 * k + 11 ≠ 6 by omega, show 2 * k + 11 ≠ 7 by omega,
    show 2 * k + 11 ≠ 8 by omega, show 2 * k + 11 ≠ 9 by omega,
    show 2 * k + 11 ≠ 10 by omega, show (2 * k + 11) % 2 = 1 by omega,
    show (2 * k + 11 - 11) / 2 = k by omega, ite_true, ite_false]

private lemma bSeq_even_tail (k : ℕ) : bSeq (2 * k + 12) = (bQuad k).2.1 := by
  unfold bSeq
  simp only [show 2 * k + 12 ≠ 0 by omega, show 2 * k + 12 ≠ 1 by omega,
    show 2 * k + 12 ≠ 2 by omega, show 2 * k + 12 ≠ 3 by omega,
    show 2 * k + 12 ≠ 4 by omega, show 2 * k + 12 ≠ 5 by omega,
    show 2 * k + 12 ≠ 6 by omega, show 2 * k + 12 ≠ 7 by omega,
    show 2 * k + 12 ≠ 8 by omega, show 2 * k + 12 ≠ 9 by omega,
    show 2 * k + 12 ≠ 10 by omega, show (2 * k + 12) % 2 ≠ 1 by omega,
    show (2 * k + 12 - 12) / 2 = k by omega, ite_false]

private lemma bSeq_step_odd (k : ℕ) :
    bSeq (2 * k + 15) = bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 15 = 2 * (k + 2) + 11 by omega,
      show 2 * k + 14 = 2 * (k + 1) + 12 by omega,
      show 2 * k + 13 = 2 * (k + 1) + 11 by omega,
      bSeq_odd_tail, bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail]
  simp only [bQuad]

private lemma bSeq_step_even (k : ℕ) :
    bSeq (2 * k + 16) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 16 = 2 * (k + 2) + 12 by omega,
      show 2 * k + 15 = 2 * (k + 2) + 11 by omega,
      bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail]
  simp only [bQuad]

private lemma bQuad_pos_mono (k : ℕ) :
    578 ≤ (bQuad k).1 ∧
    (bQuad k).1 < (bQuad k).2.1 ∧
    2 * (bQuad k).2.1 < (bQuad k).2.2.2 ∧
    (bQuad k).2.1 < (bQuad k).2.2.1 ∧
    (bQuad k).2.2.1 < (bQuad k).2.2.2 ∧
    (bQuad k).2.2.2 < (bQuad k).2.2.1 + 2 * (bQuad k).2.1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bQuad] at *
    omega

private lemma bSeq_lt_succ (n : ℕ) : bSeq n < bSeq (n + 1) := by
  by_cases hn : n < 13
  · interval_cases n <;> decide
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
      rw [show (k + 7) + (k + 7) = 2 * (k + 1) + 12 by omega,
          show 2 * (k + 1) + 12 + 1 = 2 * (k + 2) + 11 by omega,
          bSeq_even_tail, bSeq_odd_tail]
      have h := bQuad_pos_mono k
      simp only [bQuad] at *
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      rw [show 2 * (k + 6) + 1 = 2 * (k + 1) + 11 by omega,
          show 2 * (k + 1) + 11 + 1 = 2 * (k + 1) + 12 by omega,
          bSeq_odd_tail, bSeq_even_tail]
      exact (bQuad_pos_mono (k + 1)).2.1

private lemma bSeq_strictMono : StrictMono bSeq :=
  strictMono_nat_of_lt_succ bSeq_lt_succ

private lemma bSeq_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bSeq n := by
  have := bSeq_strictMono (show 0 < n by omega)
  change 0 < bSeq n at this
  omega

private lemma bSeq_even_double_lt (k : ℕ) :
    2 * bSeq (2 * k + 12) < bSeq (2 * k + 14) := by
  rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega, bSeq_even_tail, bSeq_even_tail]
  have h := bQuad_pos_mono k
  rw [← (bQuad_shift k).2]
  exact h.2.2.1

private lemma bSeq_even_lt_odd_add (k : ℕ) :
    bSeq (2 * k + 14) < bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega,
      show 2 * k + 13 = 2 * (k + 1) + 11 by omega,
      bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail,
      ← (bQuad_shift k).2, ← (bQuad_shift k).1]
  exact (bQuad_pos_mono k).2.2.2.2.2

private def bList : ℕ → List ℕ
  | 0 => []
  | n + 1 => bList n ++ [bSeq (n + 1)]

private lemma mem_bList_iff (n x : ℕ) :
    x ∈ bList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ bSeq i = x := by
  induction n with
  | zero =>
    simp only [bList, List.not_mem_nil, false_iff]
    rintro ⟨i, hi1, hi0, _⟩
    omega
  | succ n ih =>
    simp only [bList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi1, hin, hix⟩ | rfl)
      · exact ⟨i, hi1, by omega, hix⟩
      · exact ⟨n + 1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hin1, rfl⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hi1, hin, rfl⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inr rfl

private lemma bList_nodup (n : ℕ) : (bList n).Nodup := by
  induction n with
  | zero => simp [bList]
  | succ n ih =>
    rw [bList, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    rw [mem_bList_iff] at hx
    obtain ⟨i, _, hin, hi_eq⟩ := hx
    have hlt := bSeq_strictMono (show i < n + 1 by omega)
    omega

private lemma bList_pos (n : ℕ) : ∀ x ∈ bList n, 1 ≤ x := by
  intro x hx
  rw [mem_bList_iff] at hx
  obtain ⟨i, hi1, _, rfl⟩ := hx
  exact bSeq_pos hi1

private def bSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => bSum n + bSeq (n + 1)

private lemma bSum_even_tail (k : ℕ) :
    bSum (2 * k + 14) = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs1 : 2 * (k + 1) + 14 = (2 * k + 14) + 2 := by omega
    rw [hs1]
    change bSum (2 * k + 14) + bSeq (2 * k + 15) + bSeq (2 * k + 16) =
      2 * bSeq (2 * k + 16) + 2 * bSeq (2 * k + 14)
    have ho := bSeq_step_odd k
    have he := bSeq_step_even k
    omega

private def HasSubSum : ℕ → ℕ → Prop
  | 0, x => x = 0
  | n + 1, x => HasSubSum n x ∨ (bSeq (n + 1) ≤ x ∧ HasSubSum n (x - bSeq (n + 1)))

private lemma hasSubSum_iff_finset (n x : ℕ) :
    HasSubSum n x ↔ ∃ t ⊆ (bList n).toFinset, (∑ y ∈ t, y) = x := by
  induction n generalizing x with
  | zero =>
    simp only [HasSubSum, bList, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, rfl⟩
    · rintro ⟨t, rfl, h⟩; simpa using h.symm
  | succ n ih =>
    have hnot_mem : bSeq (n + 1) ∉ (bList n).toFinset := by
      simp only [List.mem_toFinset, mem_bList_iff]
      rintro ⟨i, _, hin, heq⟩
      have := bSeq_strictMono (show i < n + 1 by omega)
      omega
    have hto : (bList (n + 1)).toFinset = insert (bSeq (n + 1)) (bList n).toFinset := by
      ext y
      simp [bList, or_comm]
    rw [HasSubSum, ih, ih, hto]
    constructor
    · rintro (⟨t, ht, hsum⟩ | ⟨hle, t, ht, hsum⟩)
      · exact ⟨t, Finset.Subset.trans ht (Finset.subset_insert _ _), hsum⟩
      · refine ⟨insert (bSeq (n + 1)) t, Finset.insert_subset_insert _ ht, ?_⟩
        rw [Finset.sum_insert (fun hm => hnot_mem (ht hm)), hsum]
        omega
    · rintro ⟨t, ht, hsum⟩
      by_cases hm : bSeq (n + 1) ∈ t
      · right
        have hsub : t.erase (bSeq (n + 1)) ⊆ (bList n).toFinset := by
          intro y hy
          have hyt := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ bSeq (n + 1) := Finset.ne_of_mem_erase hy
          rcases Finset.mem_insert.mp (ht hyt) with rfl | hmem
          · exact False.elim (hy_ne rfl)
          · exact hmem
        have hsum_er : bSeq (n + 1) + ∑ y ∈ t.erase (bSeq (n + 1)), y = x :=
          (Finset.add_sum_erase t (fun y => y) hm).trans hsum
        exact ⟨by omega, t.erase (bSeq (n + 1)), hsub, by omega⟩
      · left
        refine ⟨t, fun y hy => ?_, hsum⟩
        rcases Finset.mem_insert.mp (ht hy) with rfl | hmem
        · exact False.elim (hm hy)
        · exact hmem

private def isLowGap (n x : ℕ) : Prop :=
  (4 ≤ n ∧ x = 8) ∨
  (7 ≤ n ∧ x = 50) ∨
  (9 ≤ n ∧ x = 134) ∨
  (11 ≤ n ∧ (x = 452 ∨ x = 536)) ∨
  (∃ k : ℕ, 2 * k + 13 ≤ n ∧ x = 2 * bSeq (2 * k + 12))

private def goodSumProp (n x : ℕ) : Prop :=
  x ≤ bSum n ∧ ¬isLowGap n x ∧ ¬isLowGap n (bSum n - x)

private def isLowGapBool (n x : ℕ) : Bool :=
  (4 ≤ n && x == 8) ||
  (7 ≤ n && x == 50) ||
  (9 ≤ n && x == 134) ||
  (11 ≤ n && (x == 452 || x == 536)) ||
  (13 ≤ n && x == 1256)

private def goodSumBool (n x : ℕ) : Bool :=
  (x ≤ bSum n) && !isLowGapBool n x && !isLowGapBool n (bSum n - x)

private lemma isLowGap_iff_bool {n : ℕ} (hn : n ≤ 14) (x : ℕ) :
    isLowGap n x ↔ isLowGapBool n x = true := by
  unfold isLowGap isLowGapBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (h | h | h | h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · have hk0 : k = 0 := by omega
      subst hk0
      exact Or.inr ⟨by omega, by decide⟩
  · rintro ((((h | h) | h) | h) | ⟨hn13, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hn13, by decide⟩)))

private lemma goodSumProp_iff_bool {n : ℕ} (hn : n ≤ 14) (x : ℕ) :
    goodSumProp n x ↔ goodSumBool n x = true := by
  unfold goodSumProp goodSumBool
  rw [isLowGap_iff_bool hn x, isLowGap_iff_bool hn (bSum n - x)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true, and_assoc]

private lemma bSum_mono : Monotone bSum :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right (bSum n) (bSeq (n + 1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma stepCheck_14 :
    ∀ n : Fin 14, ∀ q : Fin 64, ∀ r : Fin 80,
      let x := 80 * q.1 + r.1
      x ≤ bSum (n.1 + 1) →
      (goodSumBool n.1 x || (bSeq (n.1 + 1) ≤ x && goodSumBool n.1 (x - bSeq (n.1 + 1)))) =
        goodSumBool (n.1 + 1) x := by
  decide +kernel

private lemma hasSubSum_iff_good_le14 (n : ℕ) (hn : n ≤ 14) (x : ℕ) :
    HasSubSum n x ↔ goodSumProp n x := by
  rw [goodSumProp_iff_bool hn x]
  induction n generalizing x with
  | zero =>
    unfold HasSubSum goodSumBool bSum isLowGapBool
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · decide
    · simp [hx.ne']
  | succ n ih =>
    rw [HasSubSum, ih (by omega), ih (by omega)]
    by_cases hbound : x ≤ bSum (n + 1)
    · have hmax : bSum (n + 1) ≤ 5008 := by
        have hle := bSum_mono hn
        have h14 : bSum 14 = 5008 := by decide
        omega
      have hstep := stepCheck_14 ⟨n, by omega⟩ ⟨x / 80, by omega⟩ ⟨x % 80, by omega⟩
      dsimp only at hstep
      rw [show 80 * (x / 80) + x % 80 = x by omega] at hstep
      rw [← hstep hbound]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    · have hsum_step : bSum (n + 1) = bSum n + bSeq (n + 1) := rfl
      have h1 : goodSumBool n x = false := by
        unfold goodSumBool
        simp [show ¬(x ≤ bSum n) by omega]
      have h2 : goodSumBool n (x - bSeq (n + 1)) = false := by
        unfold goodSumBool
        simp [show ¬(x - bSeq (n + 1) ≤ bSum n) by omega]
      have h3 : goodSumBool (n + 1) x = false := by
        unfold goodSumBool
        simp [hbound]
      simp [h1, h2, h3]

private lemma odd_step_abstract {L : ℕ → Prop} {S b : ℕ}
    (hb_le : b ≤ S) (h2b : S < 2 * b)
    (hL_bound : ∀ z, L z → 0 < z ∧ z ≤ S - b)
    (hL_nosum : ∀ u v, L u → L v → u + v ≠ S - b) (x : ℕ) :
    ((x ≤ S ∧ ¬L x ∧ ¬L (S - x)) ∨
      (b ≤ x ∧ x - b ≤ S ∧ ¬L (x - b) ∧ ¬L (S - (x - b)))) ↔
    (x ≤ S + b ∧ ¬L x ∧ ¬L (S + b - x)) := by
  constructor
  · rintro (⟨hxS, hnLx, hnLSx⟩ | ⟨hbx, hxbS, hnLxb, hnLSxb⟩)
    · refine ⟨by omega, hnLx, fun hL => ?_⟩
      have := (hL_bound _ hL).2
      omega
    · refine ⟨by omega, fun hL => ?_, ?_⟩
      · have := (hL_bound _ hL).2
        omega
      · rwa [show S + b - x = S - (x - b) by omega]
  · rintro ⟨hxSb, hnLx, hnLSbx⟩
    by_cases hxb : x < b
    · left
      refine ⟨by omega, hnLx, fun hL => ?_⟩
      have := (hL_bound _ hL).2
      omega
    · by_cases hxS : S < x
      · right
        refine ⟨by omega, by omega, fun hL => ?_, ?_⟩
        · have := (hL_bound _ hL).2
          omega
        · rwa [show S - (x - b) = S + b - x by omega]
      · by_contra hboth
        have h1 : L (S - x) := by
          by_contra hc
          exact hboth (Or.inl ⟨by omega, hnLx, hc⟩)
        have h2 : L (x - b) := by
          by_contra hc
          have hSxb : ¬L (S - (x - b)) := by
            rwa [show S - (x - b) = S + b - x by omega]
          exact hboth (Or.inr ⟨by omega, by omega, hc, hSxb⟩)
        exact hL_nosum (S - x) (x - b) h1 h2 (by omega)

private lemma even_step_abstract {L L' : ℕ → Prop} {S b top : ℕ}
    (hb_le : b ≤ S) (hD_lt : S - b < top) (htop2 : 2 * top < S) (hL_top : L top)
    (hL'_iff : ∀ z, L' z ↔ L z ∨ z = S - top)
    (hL_bound : ∀ z, L z → 0 < z ∧ (z ≤ S - b ∨ z = top))
    (hL_nosum : ∀ u v, L u → L v → u + v ≠ S - b) (x : ℕ) :
    ((x ≤ S ∧ ¬L x ∧ ¬L (S - x)) ∨
      (b ≤ x ∧ x - b ≤ S ∧ ¬L (x - b) ∧ ¬L (S - (x - b)))) ↔
    (x ≤ S + b ∧ ¬L' x ∧ ¬L' (S + b - x)) := by
  have hL'_lt_b : ∀ z, L' z → z < b := by
    intro z hz
    rcases (hL'_iff z).mp hz with hLz | rfl
    · rcases (hL_bound z hLz).2 with hle | rfl <;> omega
    · omega
  constructor
  · rintro (⟨hxS, hnLx, hnLSx⟩ | ⟨hbx, hxbS, hnLxb, hnLSxb⟩)
    · refine ⟨by omega, ?_, fun hL' => absurd (hL'_lt_b _ hL') (by omega)⟩
      rw [hL'_iff]
      rintro (hLx | rfl)
      · exact hnLx hLx
      · exact hnLSx (by rwa [show S - (S - top) = top by omega])
    · refine ⟨by omega, fun hL' => absurd (hL'_lt_b _ hL') (by omega), ?_⟩
      rw [hL'_iff]
      rintro (hL | heq)
      · exact hnLSxb (by rwa [show S - (x - b) = S + b - x by omega])
      · exact hnLxb (by rwa [show x - b = top by omega])
  · rintro ⟨hxSb, hnL'x, hnL'Sbx⟩
    have hnLx : ¬L x := fun h => hnL'x ((hL'_iff x).mpr (Or.inl h))
    have hx_ne : x ≠ S - top := fun h => hnL'x ((hL'_iff x).mpr (Or.inr h))
    have hnLSbx : ¬L (S + b - x) := fun h => hnL'Sbx ((hL'_iff _).mpr (Or.inl h))
    have hSbx_ne : S + b - x ≠ S - top := fun h => hnL'Sbx ((hL'_iff _).mpr (Or.inr h))
    by_cases hxb : x < b
    · left
      refine ⟨by omega, hnLx, fun hL => ?_⟩
      rcases (hL_bound _ hL).2 with hle | heq <;> omega
    · by_cases hxS : S < x
      · right
        refine ⟨by omega, by omega, fun hL => ?_, ?_⟩
        · rcases (hL_bound _ hL).2 with hle | heq <;> omega
        · rwa [show S - (x - b) = S + b - x by omega]
      · by_contra hboth
        have h1 : L (S - x) := by
          by_contra hc
          exact hboth (Or.inl ⟨by omega, hnLx, hc⟩)
        have h2 : L (x - b) := by
          by_contra hc
          have hSxb : ¬L (S - (x - b)) := by
            rwa [show S - (x - b) = S + b - x by omega]
          exact hboth (Or.inr ⟨by omega, by omega, hc, hSxb⟩)
        exact hL_nosum (S - x) (x - b) h1 h2 (by omega)

private lemma isLowGap_pos {n z : ℕ} (h : isLowGap n z) : 8 ≤ z := by
  unfold isLowGap at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨k, _, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := bSeq_strictMono (show 3 < 2 * k + 12 by omega)
    change 4 < bSeq (2 * k + 12) at this
    omega

private lemma isLowGap_half_lt (k : ℕ) {n z : ℕ}
    (hz : isLowGap n z) (hlt : z < 2 * bSeq (2 * k + 12)) :
    2 * z < 2 * bSeq (2 * k + 12) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 12 = 12 by omega] at hlt ⊢
    have hb12 : bSeq 12 = 628 := by decide
    unfold isLowGap at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, _, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show 2 * 0 + 12 = 12 by omega] at hlt; omega
      · have := bSeq_strictMono (show 12 < 2 * j + 12 by omega)
        omega
  | succ k _ =>
    have hstep := bSeq_even_double_lt k
    rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega] at hstep
    unfold isLowGap at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, _, rfl⟩
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · by_cases hjk : j ≤ k
      · have hle : bSeq (2 * j + 12) ≤ bSeq (2 * k + 12) :=
          bSeq_strictMono.monotone (by omega)
        omega
      · have hgt : bSeq (2 * (k + 1) + 12) ≤ bSeq (2 * j + 12) :=
          bSeq_strictMono.monotone (by omega)
        omega

private lemma isLowGap_nosum_even_b (k n : ℕ) {u v : ℕ}
    (hu : isLowGap n u) (hv : isLowGap n v) :
    u + v ≠ 2 * bSeq (2 * k + 12) := by
  intro heq
  have hu8 := isLowGap_pos hu
  have hv8 := isLowGap_pos hv
  have h1 := isLowGap_half_lt k hu (by omega)
  have h2 := isLowGap_half_lt k hv (by omega)
  omega

private lemma hasSubSum_iff_good (n x : ℕ) :
    HasSubSum n x ↔ goodSumProp n x := by
  by_cases hn14 : n ≤ 14
  · exact hasSubSum_iff_good_le14 n hn14 x
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    clear hn14
    induction m generalizing x with
    | zero => exact hasSubSum_iff_good_le14 14 (by omega) x
    | succ m ih =>
      rw [show m + 1 + 14 = (m + 14) + 1 by omega, HasSubSum, ih, ih]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- Even step: n' = 2*k + 14
        set n' := 2 * k + 14
        have hn'_eq : k + k + 14 = n' := by omega
        rw [hn'_eq]
        set S := bSum n'
        set b := bSeq (n' + 1)
        set top := 2 * bSeq (2 * k + 12)
        have hS_eq : S = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := bSum_even_tail k
        have hb_eq : b = bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) :=
          bSeq_step_odd k
        have hL'_iff : ∀ z, isLowGap (n' + 1) z ↔ isLowGap n' z ∨ z = S - top := by
          intro z
          have hStop : S - top = 2 * bSeq (2 * k + 14) := by omega
          rw [hStop]
          unfold isLowGap
          constructor
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))
            · by_cases hjk : j ≤ k
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))))
              · have : j = k + 1 := by omega
                subst this
                right
                rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]
          · rintro ((h | h | h | h | ⟨j, hj, rfl⟩) | rfl)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega,
                by rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]⟩)))
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · -- k = 0: n' = 14, S = 5008, b = 4472, S - b = 536, top = 1256
          have hvals : S = 5008 ∧ b = 4472 ∧ top = 1256 := by decide
          apply even_step_abstract (L := isLowGap 14) (L' := isLowGap 15)
            (S := S) (b := b) (top := top)
          · omega
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by decide⟩)))
          · exact hL'_iff
          · intro z hz
            have hz8 := isLowGap_pos hz
            unfold isLowGap at hz
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hj0 : j = 0 := by omega
              subst hj0
              have : 2 * bSeq 12 = 1256 := by decide
              omega
          · intro u v hu hv
            have hD : S - b = 536 := by omega
            rw [hD]
            unfold isLowGap at hu hv
            have hb12 : 2 * bSeq 12 = 1256 := by decide
            have hu_set : u = 8 ∨ u = 50 ∨ u = 134 ∨ u = 452 ∨ u = 536 ∨ u = 1256 := by
              rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have hj0 : j = 0 := by omega
                subst hj0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb12))))
            have hv_set : v = 8 ∨ v = 50 ∨ v = 134 ∨ v = 452 ∨ v = 536 ∨ v = 1256 := by
              rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have hj0 : j = 0 := by omega
                subst hj0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb12))))
            omega
        · -- k >= 1: S - b = 2 * bSeq(2*(k-1) + 12)
          obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
          have h13 : bSeq (2 * (q + 1) + 13) = bSeq (2 * (q + 1) + 14) - 2 * bSeq (2 * q + 12) := by
            have he := bSeq_step_even q
            rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
                show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at he
            omega
          have hSb : S - b = 2 * bSeq (2 * q + 12) := by
            have hd := bSeq_even_double_lt q
            rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
            have hlt14 : bSeq (2 * (q + 1) + 12) < bSeq (2 * (q + 1) + 14) :=
              bSeq_strictMono (by omega)
            omega
          have hb_le : b ≤ S := by
            have := bSeq_strictMono (show 2 * (q + 1) + 13 < 2 * (q + 1) + 14 by omega)
            omega
          have htop_lt : 2 * top < S := by
            have hd := bSeq_even_double_lt (q + 1)
            omega
          have hD_lt : S - b < top := by
            rw [hSb]
            have := bSeq_strictMono (show 2 * q + 12 < 2 * (q + 1) + 12 by omega)
            omega
          apply even_step_abstract (L := isLowGap n') (L' := isLowGap (n' + 1))
            (S := S) (b := b) (top := top) hb_le hD_lt htop_lt
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 1, by omega, rfl⟩)))
          · exact hL'_iff
          · intro z hz
            refine ⟨by have := isLowGap_pos hz; omega, ?_⟩
            rw [hSb]
            unfold isLowGap at hz
            have hb12_ge : 628 ≤ bSeq (2 * q + 12) := by
              have hle : bSeq 12 ≤ bSeq (2 * q + 12) := bSeq_strictMono.monotone (by omega)
              have : bSeq 12 = 628 := by decide
              omega
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hjq : j ≤ q
              · left
                have := bSeq_strictMono.monotone (show 2 * j + 12 ≤ 2 * q + 12 by omega)
                omega
              · right
                have hjeq : j = q + 1 := by omega
                subst hjeq; rfl
          · intro u v hu hv
            rw [hSb]
            exact isLowGap_nosum_even_b q n' hu hv
      · -- Odd step: n' = 2*k + 15
        set n' := 2 * k + 15
        set S := bSum n'
        set b := bSeq (n' + 1)
        have hS_eq : S = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
          change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
          rw [bSum_even_tail k]
        have hb_eq : b = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := bSeq_step_even k
        have hSb : S - b = 2 * bSeq (2 * k + 14) := by omega
        have hL_same : ∀ z, isLowGap (n' + 1) z ↔ isLowGap n' z := by
          intro z
          unfold isLowGap
          constructor
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
        have h2b : S < 2 * b := by
          have ho := bSeq_step_odd k
          have hub := bSeq_even_lt_odd_add k
          omega
        have h_equiv := odd_step_abstract (L := isLowGap n') (S := S) (b := b)
          (by omega) h2b
          (by
            intro z hz
            refine ⟨by have := isLowGap_pos hz; omega, ?_⟩
            rw [hSb]
            unfold isLowGap at hz
            have hb14_ge : 1876 ≤ bSeq (2 * k + 14) := by
              have hle : bSeq 14 ≤ bSeq (2 * k + 14) := bSeq_strictMono.monotone (by omega)
              have : bSeq 14 = 1876 := by decide
              omega
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hj_le : 2 * j + 12 ≤ 2 * k + 14 := by omega
              have := bSeq_strictMono.monotone hj_le
              omega)
          (by
            intro u v hu hv
            rw [hSb, show 2 * k + 14 = 2 * (k + 1) + 12 by omega]
            exact isLowGap_nosum_even_b (k + 1) n' hu hv) x
        unfold goodSumProp
        change _ ↔ x ≤ S + b ∧ ¬isLowGap (n' + 1) x ∧ ¬isLowGap (n' + 1) (S + b - x)
        rw [hL_same x, hL_same (S + b - x)]
        exact h_equiv

private lemma prod_pair_reachable {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    Reachable (bList n).toFinset (bSeq i * bSeq j) := by
  have hi_mem : bSeq i ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]
    exact ⟨i, hi1, by omega, rfl⟩
  have hj_mem : bSeq j ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]
    exact ⟨j, by omega, hjn, rfl⟩
  have hne : bSeq i ≠ bSeq j := ne_of_lt (bSeq_strictMono hij)
  refine ⟨{bSeq i, bSeq j}, ?_, Finset.insert_nonempty _ _, Or.inr ?_⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · rw [Finset.prod_pair hne]

private lemma prod_triple_536 {n : ℕ} (hn : 8 ≤ n) :
    Reachable (bList n).toFinset 536 := by
  have h2 : (2 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨2, by omega, by omega, by decide⟩
  have h4 : (4 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨3, by omega, by omega, by decide⟩
  have h67 : (67 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨8, by omega, hn, by decide⟩
  refine ⟨{2, 4, 67}, ?_, Finset.insert_nonempty _ _, Or.inr (by decide)⟩
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

private lemma isLowGap_mono {n n' x : ℕ} (hnn : n ≤ n') (h : isLowGap n x) :
    isLowGap n' x := by
  unfold isLowGap at h ⊢
  rcases h with h | h | h | h | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨by omega, h.2⟩
  · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))

private lemma lowGap_succ_reachable {n m : ℕ} (h : isLowGap (n + 1) m) :
    Reachable (bList n).toFinset m := by
  unfold isLowGap at h
  rcases h with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · simpa [show bSeq 2 * bSeq 3 = 8 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 3) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 6 = 50 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 6) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 8 = 134 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 8) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 10 = 452 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 10) (by omega) (by omega) (by omega)
  · exact prod_triple_536 (by omega)
  · have hb2 : bSeq 2 = 2 := by decide
    rw [← hb2]
    exact prod_pair_reachable (n := n) (i := 2) (j := 2 * k + 12)
      (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private lemma lowGap_or_good_le13 :
    ∀ r : Fin 14, 1 ≤ r.1 → ∀ q : Fin 32, ∀ s : Fin 60,
      let x := 60 * q.1 + s.1
      0 < x → x < bSeq (r.1 + 1) →
      (goodSumBool r.1 x || isLowGapBool (r.1 + 1) x) = true := by
  decide +kernel

private lemma lt_bSeq_succ_reachable (n m : ℕ) (hn1 : 1 ≤ n) (hm0 : 0 < m)
    (hmlt : m < bSeq (n + 1)) :
    Reachable (bList n).toFinset m := by
  by_cases hsum : HasSubSum n m
  · obtain ⟨t, ht, htsum⟩ := (hasSubSum_iff_finset n m).mp hsum
    refine ⟨t, ht, ?_, Or.inl htsum⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at htsum
    omega
  · rw [hasSubSum_iff_good] at hsum
    apply lowGap_succ_reachable
    by_cases hn13 : n ≤ 13
    · have hm_lt1920 : m < 1920 := by
        have hle : bSeq (n + 1) ≤ bSeq 14 := bSeq_strictMono.monotone (by omega)
        have h14 : bSeq 14 = 1876 := by decide
        omega
      have hv := lowGap_or_good_le13 ⟨n, by omega⟩ hn1 ⟨m / 60, by omega⟩ ⟨m % 60, by omega⟩
      dsimp only at hv
      rw [show 60 * (m / 60) + m % 60 = m by omega] at hv
      have hboth := hv hm0 hmlt
      rw [Bool.or_eq_true] at hboth
      rcases hboth with hgood | hgap
      · exact False.elim (hsum ((goodSumProp_iff_bool (by omega) m).mpr hgood))
      · exact (isLowGap_iff_bool (by omega) m).mpr hgap
    · obtain ⟨u, rfl⟩ : ∃ u, n = u + 14 := ⟨n - 14, by omega⟩
      rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- n = 2*k + 14
        have hS : bSum (k + k + 14) = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := by
          rw [show k + k + 14 = 2 * k + 14 by omega]; exact bSum_even_tail k
        have hb_next : bSeq (k + k + 14 + 1) =
            bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
          rw [show k + k + 14 + 1 = 2 * k + 15 by omega]; exact bSeq_step_odd k
        have hlt13_14 : bSeq (2 * k + 13) < bSeq (2 * k + 14) := bSeq_strictMono (by omega)
        have hm_le_S : m ≤ bSum (k + k + 14) := by omega
        by_cases hlg_m : isLowGap (k + k + 14) m
        · exact isLowGap_mono (by omega) hlg_m
        · have hg : isLowGap (k + k + 14) (bSum (k + k + 14) - m) := by
            by_contra hnc
            exact hsum ⟨hm_le_S, hlg_m, hnc⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have hmlt15 : m < 4472 :=
              lt_of_lt_of_le hmlt (show bSeq (0 + 0 + 14 + 1) ≤ 4472 by decide)
            have hS14 : bSum (0 + 0 + 14) = 5008 := by decide
            have hb12 : 2 * bSeq (2 * 0 + 12) = 1256 := by decide
            unfold isLowGap at hg
            have hm_eq : m = 3752 := by
              rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · have hj0 : j = 0 := by omega
                subst hj0
                omega
            subst hm_eq
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by decide⟩)))
          · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
            have h13 := bSeq_step_even q
            rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
                show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at h13
            have hd := bSeq_even_double_lt q
            rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
            have hSb_diff : bSum ((q + 1) + (q + 1) + 14) - bSeq ((q + 1) + (q + 1) + 14 + 1) =
                2 * bSeq (2 * q + 12) := by omega
            have hb12_ge : 628 ≤ bSeq (2 * q + 12) := by
              have hle : bSeq 12 ≤ bSeq (2 * q + 12) := bSeq_strictMono.monotone (by omega)
              have h12 : bSeq 12 = 628 := by decide
              omega
            unfold isLowGap at hg
            have hm_eq : m = 2 * bSeq (2 * (q + 1) + 14) := by
              rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · by_cases hjq : j ≤ q
                · have := bSeq_strictMono.monotone (show 2 * j + 12 ≤ 2 * q + 12 by omega)
                  omega
                · have hjeq : j = q + 1 := by omega
                  subst hjeq
                  omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 2, by omega, by
              rw [show 2 * (q + 2) + 12 = 2 * (q + 1) + 14 by omega]; exact hm_eq⟩)))
      · -- n = 2*k + 15
        have hS : bSum (2 * k + 1 + 14) =
            2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
          rw [show 2 * k + 1 + 14 = (2 * k + 14) + 1 by omega]
          change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
          rw [bSum_even_tail k]
        have hb_next : bSeq (2 * k + 1 + 14 + 1) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
          rw [show 2 * k + 1 + 14 + 1 = 2 * k + 16 by omega]; exact bSeq_step_even k
        have hb14_ge : 1876 ≤ bSeq (2 * k + 14) := by
          have hle : bSeq 14 ≤ bSeq (2 * k + 14) := bSeq_strictMono.monotone (by omega)
          have h14 : bSeq 14 = 1876 := by decide
          omega
        have hm_le_S : m ≤ bSum (2 * k + 1 + 14) := by omega
        have hncomp : ¬isLowGap (2 * k + 1 + 14) (bSum (2 * k + 1 + 14) - m) := by
          intro hg
          unfold isLowGap at hg
          rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · have hj_le : 2 * j + 12 ≤ 2 * k + 14 := by omega
            have := bSeq_strictMono.monotone hj_le
            omega
        have hlg_m : isLowGap (2 * k + 1 + 14) m := by
          by_contra hnl
          exact hsum ⟨hm_le_S, hnl, hncomp⟩
        exact isLowGap_mono (by omega) hlg_m

private lemma not_hasSubSum_bSeq_succ (n : ℕ) : ¬HasSubSum n (bSeq (n + 1)) := by
  rw [hasSubSum_iff_good]
  intro ⟨hle, _, hncomp⟩
  by_cases hn13 : n ≤ 13
  · interval_cases n
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact absurd hle (by decide)
    · exact hncomp (Or.inr (Or.inl ⟨by omega, by decide⟩))
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact hncomp (Or.inr (Or.inr (Or.inl ⟨by omega, by decide⟩)))
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by decide)⟩))))
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by decide)⟩))))
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by decide⟩))))
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 14 := ⟨n - 14, by omega⟩
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by decide)⟩))))
      · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
        have hS : bSum ((q + 1) + (q + 1) + 14) =
            2 * bSeq (2 * (q + 1) + 14) + 2 * bSeq (2 * (q + 1) + 12) := by
          rw [show (q + 1) + (q + 1) + 14 = 2 * (q + 1) + 14 by omega]
          exact bSum_even_tail (q + 1)
        have hb_next : bSeq ((q + 1) + (q + 1) + 14 + 1) =
            bSeq (2 * (q + 1) + 14) + bSeq (2 * (q + 1) + 13) + 2 * bSeq (2 * (q + 1) + 12) := by
          rw [show (q + 1) + (q + 1) + 14 + 1 = 2 * (q + 1) + 15 by omega]
          exact bSeq_step_odd (q + 1)
        have h13 := bSeq_step_even q
        rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
            show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at h13
        have hd := bSeq_even_double_lt q
        rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
        have hlt14 : bSeq (2 * (q + 1) + 12) < bSeq (2 * (q + 1) + 14) :=
          bSeq_strictMono (by omega)
        exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, by omega, by omega⟩))))
    · have hS : bSum (2 * k + 1 + 14) =
          2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
        rw [show 2 * k + 1 + 14 = (2 * k + 14) + 1 by omega]
        change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
        rw [bSum_even_tail k]
      have hb_next : bSeq (2 * k + 1 + 14 + 1) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
        rw [show 2 * k + 1 + 14 + 1 = 2 * k + 16 by omega]
        exact bSeq_step_even k
      exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, by
        rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]; omega⟩))))

private lemma nat_sInf_eq_val {S : Set ℕ} {b : ℕ} (hb : b ∈ S) (hmin : ∀ m ∈ S, b ≤ m) :
    sInf S = b :=
  le_antisymm (Nat.sInf_le hb) (le_csInf ⟨b, hb⟩ hmin)

private lemma bList_getLast_getD (n : ℕ) : (bList n).getLast?.getD 0 = bSeq n := by
  cases n with
  | zero => rfl
  | succ n => simp [bList]


/-- Include a factor only if it could occur in a representation of d. -/
private def cap (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let x := bSeq (n+1)
    if d % x == 0 then cap d n * x else cap d n

private def certify : ℕ → Bool
  | 0 => true
  | n+1 => certify n && decide (cap (bSeq (n+2)) (n+1) < bSeq (n+2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem verified : certify 316 = true := by
  decide +kernel

private theorem certify_sound {k : ℕ} (h : certify k = true) (n : ℕ)
    (hn : 1 ≤ n) (hk : n ≤ k) : cap (bSeq (n+1)) n < bSeq (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [certify, Bool.and_eq_true] at h
    rcases hk.eq_or_lt with eq | lt
    · subst n
      exact of_decide_eq_true h.2
    · exact ih h.1 (by omega)

private theorem prod_le_cap (d n : ℕ) (t : Finset ℕ) (ht : t ⊆ (bList n).toFinset)
    (hd : ∀ x ∈ t, x ∣ d) : (∏ x ∈ t, x) ≤ cap d n := by
  induction n generalizing t with
  | zero =>
    have h : t = ∅ := by simpa [bList] using ht
    simp [h,cap]
  | succ n ih =>
    have sub : t.erase (bSeq (n+1)) ⊆ (bList n).toFinset := by
      intro y hy
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hy
      have hy' := ht mem
      rw [bList] at hy'
      simpa [ne] using hy'
    have prev := ih _ sub (fun y hy => hd y (Finset.mem_erase.mp hy).2)
    rw [cap]
    by_cases last : bSeq (n+1) ∈ t
    · have rem := Nat.mod_eq_zero_of_dvd (hd _ last)
      rw [if_pos (beq_iff_eq.mpr rem), ← Finset.insert_erase last,
        Finset.prod_insert (Finset.notMem_erase _ _), mul_comm]
      exact Nat.mul_le_mul_right _ prev
    · rw [Finset.erase_eq_of_notMem last] at prev
      split
      · exact prev.trans (Nat.le_mul_of_pos_right _ (bSeq_pos (by omega)))
      · exact prev

private theorem product_gap (n : ℕ) (hn : 1 ≤ n) (hk : n ≤ 316)
    (t : Finset ℕ) (ht : t ⊆ (bList n).toFinset) : (∏ x ∈ t, x) ≠ bSeq (n+1) := by
  intro eq
  have le := prod_le_cap (bSeq (n+1)) n t ht (by
    intro x hx
    rw [← eq]
    exact Finset.dvd_prod_of_mem (fun y : ℕ => y) hx)
  rw [eq] at le
  exact (certify_sound verified n hn hk).not_ge le

private theorem greedy_eq (n : ℕ) (hn : n ≤ 317) : terms n = bList n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [terms, ih (by omega), bList]
      congr 1
      apply List.singleton_inj.mpr
      apply nat_sInf_eq_val
      · refine ⟨bSeq_pos (by omega), ?_⟩
        rintro ⟨t, ht, _, hs | hp⟩
        · exact not_hasSubSum_bSeq_succ (m+1)
            ((hasSubSum_iff_finset (m+1) _).mpr ⟨t, ht, hs⟩)
        · exact product_gap (m+1) (by omega) (by omega) t ht hp
      · intro x ⟨hx, miss⟩
        by_contra gt
        exact miss (lt_bSeq_succ_reachable (m+1) x (by omega) hx (by omega))

private theorem term_eq (n : ℕ) (hn : n ≤ 317) : a n = bSeq n := by
  rw [a, greedy_eq n hn, bList_getLast_getD]

end A065026Finite

open A065026Finite

theorem OMA.solution : OMA.R_oeis_a065026_R1_H1_R1.H1 := by
  intro n lo hi even t sub _ eq
  obtain ⟨k, hk⟩ := even
  have step := bSeq_step_even (k-8)
  rw [show 2 * (k-8) + 16 = n by omega,
      show 2 * (k-8) + 15 = n-1 by omega,
      show 2 * (k-8) + 12 = n-4 by omega] at step
  rw [greedy_eq (n-1) (by omega)] at sub
  rw [term_eq (n-1) (by omega), term_eq (n-4) (by omega), ← step] at eq
  apply product_gap (n-1) (by omega) (by omega) t sub
  rwa [show n-1+1 = n by omega]
