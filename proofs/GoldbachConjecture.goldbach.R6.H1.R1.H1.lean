import OMAReductions.R_GoldbachConjecture_goldbach_R6_H1_R1

open Finset

/- For a prime p, log p ≥ floor(log₂ p) * log 2 ≥ (2/3) floor(log₂ p).
   The exact integer prefix sum suffices to prove the original real inequality. -/
private def contribution (r a : ℕ) : ℕ :=
  if 1 ≤ a ∧ 2 ≤ 6*a+r ∧ Nat.minFac (6*a+r) = 6*a+r then Nat.log2 (6*a+r) else 0

private def expMass (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => expMass r a + contribution r a

private lemma expMass_eq (r m : ℕ) :
    expMass r m = ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
      Nat.log2 (6*a+r) := by
  induction m with
  | zero => simp [expMass]
  | succ m ih =>
    rw [expMass, ih]
    by_cases hm : 1 ≤ m
    · have hs : Ico 1 (m+1) = insert m (Ico 1 m) := by
        ext a
        simp only [mem_Ico, mem_insert]
        omega
      rw [hs]
      by_cases hp : Nat.Prime (6*m+r)
      · rw [Finset.filter_insert, if_pos hp, sum_insert]
        · have hc : contribution r m = Nat.log2 (6*m+r) := by
            unfold contribution
            rw [if_pos ⟨hm, Nat.prime_def_minFac.mp hp⟩]
          rw [hc, Nat.add_comm]
        · simp
      · rw [Finset.filter_insert, if_neg hp]
        have hc : contribution r m = 0 := by
          unfold contribution
          exact if_neg (fun h => hp (Nat.prime_def_minFac.mpr h.2))
        rw [hc, Nat.add_zero]
    · have : m = 0 := by omega
      subst m
      simp [contribution]

private lemma log_lower (n : ℕ) (hn : 0 < n) :
    (2 / 3 : ℝ) * (Nat.log2 n : ℝ) ≤ Real.log (n : ℝ) := by
  have hpow : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hpowR : (2 : ℝ) ^ Nat.log2 n ≤ n := by exact_mod_cast hpow
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log2 n) hpowR
  rw [Real.log_pow] at h
  have htwo : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_two_gt_d9
    linarith
  calc
    _ ≤ (Nat.log2 n : ℝ) * Real.log 2 := by
      rw [mul_comm (2/3 : ℝ)]
      exact mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ _ := h

/- The table is only a proposed witness. The kernel checks the base, every
   adjacent update against minFac, and every integer inequality. -/
private def table1 : Array ℕ := #[
  0, 0, 2, 5, 9, 9, 13, 18, 23, 23, 23, 28, 34, 40, 46, 46,
  46, 52, 58, 64, 64, 64, 70, 70, 77, 77, 84, 91, 98, 98, 98, 105,
  105, 112, 119, 119, 126, 126, 133, 140, 140, 147, 147, 147, 147, 147, 155, 163,
  171, 171, 171, 171, 179, 187, 187, 187, 195, 203, 203, 211, 211, 211, 219, 227,
  235, 235, 235, 243, 243, 251, 251, 259, 259, 267, 275, 275, 275, 283, 291, 291,
  291, 291, 299, 299, 307, 307, 307, 307, 316, 316, 316, 325, 334, 334, 334, 334,
  343, 352, 352, 352, 352, 361, 370, 379, 388, 388, 397, 397, 406, 406, 406, 415,
  415, 424, 424, 424, 433, 433, 433, 442, 442, 442, 451, 460, 469, 469, 478, 487,
  487, 496, 496, 496, 505, 505, 505, 505, 514, 514, 523, 532, 532, 532, 532, 541,
  550, 550, 550, 559, 568, 568, 568, 568, 577, 577, 586, 586, 586, 595, 595, 595,
  595, 595, 604, 604, 604, 604, 613, 622, 622, 631, 631, 640, 640, 650, 660, 660,
  670, 670, 680, 690, 690, 690, 700, 710, 710, 710, 710, 720, 730, 740, 740, 740,
  740, 750, 750, 750, 760, 760, 760, 760, 760, 770, 770, 780, 780, 780, 790, 800,
  800, 810, 810, 810, 810, 810, 820, 820, 830, 840, 850, 850, 850, 860, 870, 870,
  870, 870, 870, 870, 870, 870, 870, 880, 880, 880, 890, 890, 890, 890, 900, 910,
  910, 910, 920, 930, 940, 940, 950, 950, 960, 970, 970, 970, 970, 970, 970, 970,
  980, 980, 990, 1000, 1000, 1000, 1010, 1010, 1020, 1020, 1020, 1030, 1030, 1040, 1040, 1050,
  1060, 1060, 1060, 1060, 1060, 1070, 1080, 1090, 1090, 1090, 1090, 1100, 1110, 1110, 1110, 1110,
  1120, 1120, 1120, 1130, 1140, 1150, 1160, 1160, 1160, 1170, 1180, 1190, 1190, 1200, 1200, 1200,
  1200, 1200, 1210, 1210, 1210, 1210, 1210, 1220, 1230, 1240, 1250, 1250, 1250, 1250, 1250, 1250,
  1250
]

private def table5 : Array ℕ := #[
  0, 0, 3, 7, 11, 15, 15, 20, 25, 30, 35, 35, 41, 41, 47, 53,
  53, 59, 65, 71, 71, 71, 78, 85, 85, 92, 92, 92, 99, 106, 113, 113,
  120, 127, 127, 127, 127, 127, 134, 141, 148, 148, 155, 163, 171, 179, 179, 187,
  187, 195, 195, 195, 203, 211, 211, 211, 211, 211, 219, 227, 235, 235, 235, 235,
  243, 251, 251, 259, 259, 259, 267, 267, 275, 275, 283, 291, 291, 299, 307, 307,
  315, 315, 323, 323, 331, 339, 339, 348, 348, 348, 348, 348, 348, 357, 366, 375,
  375, 375, 384, 393, 402, 402, 402, 411, 411, 411, 411, 420, 429, 438, 447, 447,
  447, 456, 465, 465, 465, 474, 474, 474, 483, 483, 483, 483, 492, 492, 492, 501,
  501, 510, 510, 510, 510, 519, 519, 528, 528, 537, 546, 546, 555, 555, 555, 564,
  573, 573, 573, 582, 591, 591, 591, 591, 600, 600, 600, 609, 609, 618, 627, 636,
  636, 636, 645, 654, 663, 663, 663, 663, 663, 672, 681, 681, 691, 691, 691, 701,
  701, 711, 711, 711, 711, 711, 721, 731, 741, 751, 751, 751, 751, 751, 751, 751,
  761, 761, 771, 771, 771, 781, 791, 801, 801, 801, 801, 811, 821, 831, 831, 831,
  831, 831, 841, 841, 841, 851, 861, 871, 871, 881, 891, 891, 901, 901, 901, 901,
  901, 901, 901, 911, 921, 931, 931, 931, 931, 931, 931, 941, 941, 941, 951, 961,
  971, 971, 981, 981, 981, 981, 981, 991, 1001, 1011, 1021, 1021, 1031, 1031, 1041, 1041,
  1041, 1041, 1041, 1051, 1061, 1061, 1071, 1071, 1081, 1081, 1081, 1091, 1101, 1111, 1121, 1121,
  1121, 1131, 1131, 1131, 1131, 1131, 1141, 1141, 1141, 1141, 1141, 1151, 1151, 1161, 1161, 1171,
  1171, 1181, 1181, 1181, 1181, 1181, 1181, 1181, 1181, 1181, 1191, 1191, 1191, 1191, 1201, 1201,
  1211, 1211, 1211, 1211, 1221, 1221, 1221, 1221, 1231, 1241, 1241, 1251, 1251, 1261, 1271, 1281,
  1281
]

private def reading (r m : ℕ) : ℕ :=
  if r = 1 then table1[m]?.getD 0 else table5[m]?.getD 0

set_option maxRecDepth 100000 in
private lemma reading_zero (r : ℕ) : reading r 0 = 0 := by
  unfold reading
  split <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma reading_step : ∀ a : Fin 320,
    reading 1 (a.val+1) = reading 1 a.val + contribution 1 a.val ∧
    reading 5 (a.val+1) = reading 5 a.val + contribution 5 a.val := by
  decide +kernel

private lemma reading_eq (r m : ℕ) (hr : r = 1 ∨ r = 5) (hm : m ≤ 320) :
    reading r m = expMass r m := by
  induction m with
  | zero => exact reading_zero r
  | succ a ih =>
    have hs := reading_step ⟨a, by omega⟩
    have h : reading r (a+1) = reading r a + contribution r a := by
      rcases hr with rfl | rfl
      · exact hs.1
      · exact hs.2
    rw [h, ih (by omega), expMass]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma table_bound : ∀ m : Fin 321, 20 ≤ m.val →
    3*m.val ≤ reading 1 m.val ∧ 3*m.val ≤ reading 5 m.val := by
  decide +kernel

private lemma bounded_mass (m : ℕ) (hm : 20 ≤ m) (hM : m ≤ 320) :
    3*m ≤ expMass 1 m ∧ 3*m ≤ expMass 5 m := by
  have h := table_bound ⟨m, by omega⟩ hm
  change 3*m ≤ reading 1 m ∧ 3*m ≤ reading 5 m at h
  rw [reading_eq 1 m (Or.inl rfl) hM, reading_eq 5 m (Or.inr rfl) hM] at h
  exact h

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R6_H1_R1.H1 := by
  intro m hm hM r hr
  have hb := bounded_mass m hm hM
  have hi : 3*m ≤ expMass r m := by
    rcases hr with rfl | rfl
    · exact hb.1
    · exact hb.2
  rw [expMass_eq] at hi
  have hh : (3 : ℝ) * m ≤ ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
      (Nat.log2 (6*a+r) : ℝ) := by exact_mod_cast hi
  calc
    2 * (m : ℝ) ≤ (2 / 3 : ℝ) * (∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
        (Nat.log2 (6*a+r) : ℝ)) := by linarith
    _ = ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
        (2 / 3 : ℝ) * (Nat.log2 (6*a+r) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      exact log_lower _ (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1; omega)
