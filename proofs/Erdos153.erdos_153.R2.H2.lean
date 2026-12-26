import OMAReductions.R_Erdos153_erdos_153_R2

-- Credit: @longvvy

open Finset

-- The selected suffix dominates every forward partial sum, including the empty one.
private lemma risingSun (n : ℕ) (g M : ℕ → ℝ) (t : ℝ)
    (h : ∀ i < n, t < M i ↔ ∃ j, i < j ∧ j ≤ n ∧ 0 < ∑ k ∈ Ico i j, (g k - t)) :
    0 ≤ ∑ i ∈ range n, if t < M i then g i - t else 0 := by
  let f := fun i => if t < M i then g i - t else 0
  have aux (i : ℕ) (hi : i ≤ n) : ∀ j, i ≤ j → j ≤ n →
      ∑ k ∈ Ico i j, (g k - t) ≤ ∑ k ∈ Ico i n, f k := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro j hj hj'
      obtain rfl := le_antisymm hj hj'
      simp
    | of_succ i hi ih =>
      intro j hij hj
      rw [sum_eq_sum_Ico_succ_bot hi f]
      by_cases ht : t < M i
      · rw [show f i = g i - t from if_pos ht]
        have step (l : ℕ) (hil : i < l) (hl : l ≤ n) :
            ∑ k ∈ Ico i l, (g k - t) ≤ g i - t + ∑ k ∈ Ico (i+1) n, f k := by
          rw [sum_eq_sum_Ico_succ_bot hil]
          exact add_le_add_right (ih l hil hl) _
        rcases hij.eq_or_lt with rfl | hij'
        · obtain ⟨l, hil, hl, hp⟩ := (h i hi).mp ht
          simpa using hp.le.trans (step l hil hl)
        exact step j hij' hj
      · rw [show f i = 0 from if_neg ht, zero_add]
        have hn : 0 ≤ ∑ k ∈ Ico (i+1) n, f k := by simpa using ih (i+1) le_rfl hi
        apply le_trans _ hn
        rcases hij.eq_or_lt with rfl | hij'
        · simp
        exact le_of_not_gt fun hp => ht ((h i hi).mpr ⟨j, hij', hj, hp⟩)
  simpa [f, Nat.Ico_zero_eq_range] using aux 0 (Nat.zero_le n) 0 le_rfl (Nat.zero_le n)

-- Between consecutive levels the active indices are constant, so midpoint sums are exact.
private lemma sumLevels (n : ℕ) (g M : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ ∑ i ∈ range n, if t < M i then g i - t else 0)
    (s : Finset ℝ) (a : ℝ) (ha : ∀ b ∈ s, a < b)
    (hs : ∀ i < n, a < M i → M i ∈ s) :
    ∑ i ∈ range n, (2 * g i * min (M i) a - min (M i) a ^ 2) ≤
      ∑ i ∈ range n, (2 * g i * M i - M i ^ 2) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    apply le_of_eq
    refine sum_congr rfl fun i hi => ?_
    rw [min_eq_left (le_of_not_gt fun e => notMem_empty _ (hs i (mem_range.mp hi) e))]
  | insert b s hb ih =>
    have hab := ha b (mem_insert_self _ _)
    refine le_trans ?_ (ih b hb fun i hi hbi =>
      (mem_insert.mp (hs i hi (hab.trans hbi))).resolve_left hbi.ne')
    apply sub_nonneg.mp
    have hp := mul_nonneg (show 0 ≤ 2 * (b - a) by linarith) (h ((a+b)/2))
    rw [mul_sum] at hp
    rw [← sum_sub_distrib]
    refine hp.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    by_cases e : a < M i
    · have hbi : b ≤ M i := by
        rcases mem_insert.mp (hs i (mem_range.mp hi) e) with he | he
        · exact he.ge
        exact (hb _ he).le
      rw [if_pos (show (a+b)/2 < M i by linarith), min_eq_right hbi, min_eq_right e.le]
      ring
    · rw [if_neg (show ¬ (a+b)/2 < M i by linarith), min_eq_left ((le_of_not_gt e).trans hab.le),
        min_eq_left (le_of_not_gt e), mul_zero, sub_self]

theorem OMA.solution : OMA.R_Erdos153_erdos_153_R2.H2 := by
  intro n g w hg hw
  let A := fun i j : ℕ => (∑ k ∈ Ico i j, g k) / (↑(j-i : ℕ) : ℝ)
  have ex (i : ℕ) : ∃ m : ℝ, i < n → w i ≤ m ∧ ∀ t : ℝ,
      t < m ↔ ∃ j, i < j ∧ j ≤ n ∧ 0 < ∑ k ∈ Ico i j, (g k - t) := by
    by_cases hi : i < n
    · obtain ⟨l, hl, hm⟩ := exists_max_image (Ioc i n) (A i) ⟨n, mem_Ioc.mpr ⟨hi, le_rfl⟩⟩
      obtain ⟨hil, hln⟩ := mem_Ioc.mp hl
      have pos (j : ℕ) (hj : i < j) : (0 : ℝ) < ↑(j-i : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
      have test (t : ℝ) (j : ℕ) (hj : i < j) :
          t < A i j ↔ 0 < ∑ k ∈ Ico i j, (g k - t) := by
        dsimp only [A]
        rw [lt_div_iff₀ (pos j hj), sum_sub_distrib, sum_const,
          nsmul_eq_mul, Nat.card_Ico, sub_pos, mul_comm t]
      refine ⟨A i l, fun _ => ⟨?_, fun t => ⟨fun ht => ⟨l, hil, hln, (test t l hil).mp ht⟩, ?_⟩⟩⟩
      · rcases (hw i hi).2 with he | ⟨j, hj, hn, hle⟩
        · rw [he]
          exact div_nonneg (sum_nonneg fun k hk => hg k ((mem_Ico.mp hk).2.trans_le hln)) (pos l hil).le
        exact ((le_div_iff₀ (pos j hj)).mpr hle).trans (hm j (mem_Ioc.mpr ⟨hj, hn⟩))
      · rintro ⟨j, hj, hn, hgt⟩
        exact ((test t j hj).mpr hgt).trans_le (hm j (mem_Ioc.mpr ⟨hj, hn⟩))
    exact ⟨0, fun h => (hi h).elim⟩
  choose M hM using ex
  have h := sumLevels n g M (fun t => risingSun n g M t fun i hi => (hM i hi).2 t)
    (((range n).image M).filter (0 < ·)) 0 (fun _ hb => (mem_filter.mp hb).2)
    (fun i hi hp => mem_filter.mpr ⟨mem_image_of_mem M (mem_range.mpr hi), hp⟩)
  have h0 (i : ℕ) (hi : i ∈ range n) := (hw i (mem_range.mp hi)).1.trans (hM i (mem_range.mp hi)).1
  rw [sum_eq_zero (fun i hi => by rw [min_eq_right (h0 i hi)]; ring)] at h
  rw [mul_sum]
  apply le_of_sub_nonneg
  rw [← sum_sub_distrib]
  refine (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  nlinarith [sq_nonneg (M i - 2 * g i), pow_le_pow_left₀ (hw i hi').1 (hM i hi').1 2]
