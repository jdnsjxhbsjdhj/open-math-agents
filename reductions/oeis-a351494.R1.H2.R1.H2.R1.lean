import OMAReductions.R_oeis_a351494_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351494.R1.H2.R1 at n = 180 (cases in [31, 180]). -/

namespace OMA.R_oeis_a351494_R1_H2_R1_H2_R1

private theorem exists_31 (hroot : ∀ x : ℚ, (31 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 31 * k + 1 ∧ ¬ d ∣ 31 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (31 * k + 1).Prime ∧ (31 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hroot : ∀ x : ℚ, (32 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 32 * k + 1 ∧ ¬ d ∣ 32 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (32 * k + 1).Prime ∧ (32 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hroot : ∀ x : ℚ, (33 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 33 * k + 1 ∧ ¬ d ∣ 33 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (33 * k + 1).Prime ∧ (33 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hroot : ∀ x : ℚ, (34 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 34 * k + 1 ∧ ¬ d ∣ 34 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (34 * k + 1).Prime ∧ (34 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hroot : ∀ x : ℚ, (35 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 35 * k + 1 ∧ ¬ d ∣ 35 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (35 * k + 1).Prime ∧ (35 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 7))
private theorem exists_36 (hroot : ∀ x : ℚ, (36 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 36 * k + 1 ∧ ¬ d ∣ 36 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (36 * k + 1).Prime ∧ (36 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hroot : ∀ x : ℚ, (37 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 37 * k + 1 ∧ ¬ d ∣ 37 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (37 * k + 1).Prime ∧ (37 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hroot : ∀ x : ℚ, (38 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 38 * k + 1 ∧ ¬ d ∣ 38 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (38 * k + 1).Prime ∧ (38 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hroot : ∀ x : ℚ, (39 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 39 * k + 1 ∧ ¬ d ∣ 39 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (39 * k + 1).Prime ∧ (39 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hroot : ∀ x : ℚ, (40 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 40 * k + 1 ∧ ¬ d ∣ 40 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (40 * k + 1).Prime ∧ (40 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hroot : ∀ x : ℚ, (41 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 41 * k + 1 ∧ ¬ d ∣ 41 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (41 * k + 1).Prime ∧ (41 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hroot : ∀ x : ℚ, (42 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 42 * k + 1 ∧ ¬ d ∣ 42 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (42 * k + 1).Prime ∧ (42 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hroot : ∀ x : ℚ, (43 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 43 * k + 1 ∧ ¬ d ∣ 43 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (43 * k + 1).Prime ∧ (43 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hroot : ∀ x : ℚ, (44 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 44 * k + 1 ∧ ¬ d ∣ 44 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (44 * k + 1).Prime ∧ (44 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hroot : ∀ x : ℚ, (45 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 45 * k + 1 ∧ ¬ d ∣ 45 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (45 * k + 1).Prime ∧ (45 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hroot : ∀ x : ℚ, (46 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 46 * k + 1 ∧ ¬ d ∣ 46 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (46 * k + 1).Prime ∧ (46 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hroot : ∀ x : ℚ, (47 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 47 * k + 1 ∧ ¬ d ∣ 47 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (47 * k + 1).Prime ∧ (47 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hroot : ∀ x : ℚ, (48 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 48 * k + 1 ∧ ¬ d ∣ 48 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (48 * k + 1).Prime ∧ (48 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 8))
private theorem exists_49 (hroot : ∀ x : ℚ, (49 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 49 * k + 1 ∧ ¬ d ∣ 49 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (49 * k + 1).Prime ∧ (49 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hroot : ∀ x : ℚ, (50 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 50 * k + 1 ∧ ¬ d ∣ 50 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (50 * k + 1).Prime ∧ (50 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hroot : ∀ x : ℚ, (51 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 51 * k + 1 ∧ ¬ d ∣ 51 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (51 * k + 1).Prime ∧ (51 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hroot : ∀ x : ℚ, (52 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 52 * k + 1 ∧ ¬ d ∣ 52 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (52 * k + 1).Prime ∧ (52 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hroot : ∀ x : ℚ, (53 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 53 * k + 1 ∧ ¬ d ∣ 53 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (53 * k + 1).Prime ∧ (53 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨56, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hroot : ∀ x : ℚ, (54 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 54 * k + 1 ∧ ¬ d ∣ 54 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (54 * k + 1).Prime ∧ (54 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hroot : ∀ x : ℚ, (55 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 55 * k + 1 ∧ ¬ d ∣ 55 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (55 * k + 1).Prime ∧ (55 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hroot : ∀ x : ℚ, (56 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 56 * k + 1 ∧ ¬ d ∣ 56 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (56 * k + 1).Prime ∧ (56 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hroot : ∀ x : ℚ, (57 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 57 * k + 1 ∧ ¬ d ∣ 57 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (57 * k + 1).Prime ∧ (57 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hroot : ∀ x : ℚ, (58 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 58 * k + 1 ∧ ¬ d ∣ 58 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (58 * k + 1).Prime ∧ (58 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hroot : ∀ x : ℚ, (59 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 59 * k + 1 ∧ ¬ d ∣ 59 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (59 * k + 1).Prime ∧ (59 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hroot : ∀ x : ℚ, (60 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 60 * k + 1 ∧ ¬ d ∣ 60 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (60 * k + 1).Prime ∧ (60 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hroot : ∀ x : ℚ, (61 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 61 * k + 1 ∧ ¬ d ∣ 61 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (61 * k + 1).Prime ∧ (61 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hroot : ∀ x : ℚ, (62 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 62 * k + 1 ∧ ¬ d ∣ 62 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (62 * k + 1).Prime ∧ (62 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hroot : ∀ x : ℚ, (63 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 63 * k + 1 ∧ ¬ d ∣ 63 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (63 * k + 1).Prime ∧ (63 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 9))
private theorem exists_64 (hroot : ∀ x : ℚ, (64 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 64 * k + 1 ∧ ¬ d ∣ 64 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (64 * k + 1).Prime ∧ (64 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hroot : ∀ x : ℚ, (65 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 65 * k + 1 ∧ ¬ d ∣ 65 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (65 * k + 1).Prime ∧ (65 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hroot : ∀ x : ℚ, (66 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 66 * k + 1 ∧ ¬ d ∣ 66 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (66 * k + 1).Prime ∧ (66 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hroot : ∀ x : ℚ, (67 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 67 * k + 1 ∧ ¬ d ∣ 67 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (67 * k + 1).Prime ∧ (67 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hroot : ∀ x : ℚ, (68 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 68 * k + 1 ∧ ¬ d ∣ 68 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (68 * k + 1).Prime ∧ (68 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hroot : ∀ x : ℚ, (69 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 69 * k + 1 ∧ ¬ d ∣ 69 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (69 * k + 1).Prime ∧ (69 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hroot : ∀ x : ℚ, (70 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 70 * k + 1 ∧ ¬ d ∣ 70 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (70 * k + 1).Prime ∧ (70 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hroot : ∀ x : ℚ, (71 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 71 * k + 1 ∧ ¬ d ∣ 71 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (71 * k + 1).Prime ∧ (71 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hroot : ∀ x : ℚ, (72 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 72 * k + 1 ∧ ¬ d ∣ 72 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (72 * k + 1).Prime ∧ (72 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hroot : ∀ x : ℚ, (73 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 73 * k + 1 ∧ ¬ d ∣ 73 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (73 * k + 1).Prime ∧ (73 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hroot : ∀ x : ℚ, (74 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 74 * k + 1 ∧ ¬ d ∣ 74 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (74 * k + 1).Prime ∧ (74 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hroot : ∀ x : ℚ, (75 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 75 * k + 1 ∧ ¬ d ∣ 75 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (75 * k + 1).Prime ∧ (75 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hroot : ∀ x : ℚ, (76 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 76 * k + 1 ∧ ¬ d ∣ 76 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (76 * k + 1).Prime ∧ (76 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hroot : ∀ x : ℚ, (77 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 77 * k + 1 ∧ ¬ d ∣ 77 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (77 * k + 1).Prime ∧ (77 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hroot : ∀ x : ℚ, (78 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 78 * k + 1 ∧ ¬ d ∣ 78 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (78 * k + 1).Prime ∧ (78 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hroot : ∀ x : ℚ, (79 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 79 * k + 1 ∧ ¬ d ∣ 79 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (79 * k + 1).Prime ∧ (79 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hroot : ∀ x : ℚ, (80 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 80 * k + 1 ∧ ¬ d ∣ 80 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (80 * k + 1).Prime ∧ (80 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 10))
private theorem exists_81 (hroot : ∀ x : ℚ, (81 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 81 * k + 1 ∧ ¬ d ∣ 81 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (81 * k + 1).Prime ∧ (81 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hroot : ∀ x : ℚ, (82 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 82 * k + 1 ∧ ¬ d ∣ 82 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (82 * k + 1).Prime ∧ (82 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hroot : ∀ x : ℚ, (83 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 83 * k + 1 ∧ ¬ d ∣ 83 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (83 * k + 1).Prime ∧ (83 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hroot : ∀ x : ℚ, (84 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 84 * k + 1 ∧ ¬ d ∣ 84 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (84 * k + 1).Prime ∧ (84 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hroot : ∀ x : ℚ, (85 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 85 * k + 1 ∧ ¬ d ∣ 85 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (85 * k + 1).Prime ∧ (85 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hroot : ∀ x : ℚ, (86 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 86 * k + 1 ∧ ¬ d ∣ 86 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (86 * k + 1).Prime ∧ (86 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hroot : ∀ x : ℚ, (87 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 87 * k + 1 ∧ ¬ d ∣ 87 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (87 * k + 1).Prime ∧ (87 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hroot : ∀ x : ℚ, (88 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 88 * k + 1 ∧ ¬ d ∣ 88 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (88 * k + 1).Prime ∧ (88 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hroot : ∀ x : ℚ, (89 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 89 * k + 1 ∧ ¬ d ∣ 89 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (89 * k + 1).Prime ∧ (89 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hroot : ∀ x : ℚ, (90 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 90 * k + 1 ∧ ¬ d ∣ 90 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (90 * k + 1).Prime ∧ (90 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hroot : ∀ x : ℚ, (91 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 91 * k + 1 ∧ ¬ d ∣ 91 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (91 * k + 1).Prime ∧ (91 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hroot : ∀ x : ℚ, (92 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 92 * k + 1 ∧ ¬ d ∣ 92 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (92 * k + 1).Prime ∧ (92 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hroot : ∀ x : ℚ, (93 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 93 * k + 1 ∧ ¬ d ∣ 93 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (93 * k + 1).Prime ∧ (93 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hroot : ∀ x : ℚ, (94 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 94 * k + 1 ∧ ¬ d ∣ 94 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (94 * k + 1).Prime ∧ (94 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hroot : ∀ x : ℚ, (95 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 95 * k + 1 ∧ ¬ d ∣ 95 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (95 * k + 1).Prime ∧ (95 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hroot : ∀ x : ℚ, (96 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 96 * k + 1 ∧ ¬ d ∣ 96 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (96 * k + 1).Prime ∧ (96 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hroot : ∀ x : ℚ, (97 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 97 * k + 1 ∧ ¬ d ∣ 97 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (97 * k + 1).Prime ∧ (97 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hroot : ∀ x : ℚ, (98 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 98 * k + 1 ∧ ¬ d ∣ 98 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (98 * k + 1).Prime ∧ (98 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hroot : ∀ x : ℚ, (99 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 99 * k + 1 ∧ ¬ d ∣ 99 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (99 * k + 1).Prime ∧ (99 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 11))
private theorem exists_100 (hroot : ∀ x : ℚ, (100 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 100 * k + 1 ∧ ¬ d ∣ 100 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (100 * k + 1).Prime ∧ (100 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hroot : ∀ x : ℚ, (101 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 101 * k + 1 ∧ ¬ d ∣ 101 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (101 * k + 1).Prime ∧ (101 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hroot : ∀ x : ℚ, (102 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 102 * k + 1 ∧ ¬ d ∣ 102 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (102 * k + 1).Prime ∧ (102 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hroot : ∀ x : ℚ, (103 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 103 * k + 1 ∧ ¬ d ∣ 103 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (103 * k + 1).Prime ∧ (103 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hroot : ∀ x : ℚ, (104 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 104 * k + 1 ∧ ¬ d ∣ 104 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (104 * k + 1).Prime ∧ (104 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hroot : ∀ x : ℚ, (105 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 105 * k + 1 ∧ ¬ d ∣ 105 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (105 * k + 1).Prime ∧ (105 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hroot : ∀ x : ℚ, (106 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 106 * k + 1 ∧ ¬ d ∣ 106 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (106 * k + 1).Prime ∧ (106 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hroot : ∀ x : ℚ, (107 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 107 * k + 1 ∧ ¬ d ∣ 107 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (107 * k + 1).Prime ∧ (107 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hroot : ∀ x : ℚ, (108 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 108 * k + 1 ∧ ¬ d ∣ 108 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (108 * k + 1).Prime ∧ (108 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hroot : ∀ x : ℚ, (109 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 109 * k + 1 ∧ ¬ d ∣ 109 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (109 * k + 1).Prime ∧ (109 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hroot : ∀ x : ℚ, (110 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 110 * k + 1 ∧ ¬ d ∣ 110 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (110 * k + 1).Prime ∧ (110 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hroot : ∀ x : ℚ, (111 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 111 * k + 1 ∧ ¬ d ∣ 111 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (111 * k + 1).Prime ∧ (111 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hroot : ∀ x : ℚ, (112 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 112 * k + 1 ∧ ¬ d ∣ 112 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (112 * k + 1).Prime ∧ (112 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hroot : ∀ x : ℚ, (113 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 113 * k + 1 ∧ ¬ d ∣ 113 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (113 * k + 1).Prime ∧ (113 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hroot : ∀ x : ℚ, (114 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 114 * k + 1 ∧ ¬ d ∣ 114 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (114 * k + 1).Prime ∧ (114 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hroot : ∀ x : ℚ, (115 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 115 * k + 1 ∧ ¬ d ∣ 115 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (115 * k + 1).Prime ∧ (115 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hroot : ∀ x : ℚ, (116 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 116 * k + 1 ∧ ¬ d ∣ 116 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (116 * k + 1).Prime ∧ (116 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hroot : ∀ x : ℚ, (117 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 117 * k + 1 ∧ ¬ d ∣ 117 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (117 * k + 1).Prime ∧ (117 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hroot : ∀ x : ℚ, (118 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 118 * k + 1 ∧ ¬ d ∣ 118 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (118 * k + 1).Prime ∧ (118 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hroot : ∀ x : ℚ, (119 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 119 * k + 1 ∧ ¬ d ∣ 119 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (119 * k + 1).Prime ∧ (119 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hroot : ∀ x : ℚ, (120 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 120 * k + 1 ∧ ¬ d ∣ 120 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (120 * k + 1).Prime ∧ (120 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 12))
private theorem exists_121 (hroot : ∀ x : ℚ, (121 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 121 * k + 1 ∧ ¬ d ∣ 121 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (121 * k + 1).Prime ∧ (121 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hroot : ∀ x : ℚ, (122 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 122 * k + 1 ∧ ¬ d ∣ 122 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (122 * k + 1).Prime ∧ (122 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hroot : ∀ x : ℚ, (123 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 123 * k + 1 ∧ ¬ d ∣ 123 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (123 * k + 1).Prime ∧ (123 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hroot : ∀ x : ℚ, (124 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 124 * k + 1 ∧ ¬ d ∣ 124 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (124 * k + 1).Prime ∧ (124 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hroot : ∀ x : ℚ, (125 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 125 * k + 1 ∧ ¬ d ∣ 125 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (125 * k + 1).Prime ∧ (125 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hroot : ∀ x : ℚ, (126 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 126 * k + 1 ∧ ¬ d ∣ 126 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (126 * k + 1).Prime ∧ (126 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hroot : ∀ x : ℚ, (127 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 127 * k + 1 ∧ ¬ d ∣ 127 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (127 * k + 1).Prime ∧ (127 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hroot : ∀ x : ℚ, (128 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 128 * k + 1 ∧ ¬ d ∣ 128 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (128 * k + 1).Prime ∧ (128 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hroot : ∀ x : ℚ, (129 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 129 * k + 1 ∧ ¬ d ∣ 129 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (129 * k + 1).Prime ∧ (129 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hroot : ∀ x : ℚ, (130 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 130 * k + 1 ∧ ¬ d ∣ 130 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (130 * k + 1).Prime ∧ (130 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hroot : ∀ x : ℚ, (131 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 131 * k + 1 ∧ ¬ d ∣ 131 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (131 * k + 1).Prime ∧ (131 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hroot : ∀ x : ℚ, (132 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 132 * k + 1 ∧ ¬ d ∣ 132 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (132 * k + 1).Prime ∧ (132 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hroot : ∀ x : ℚ, (133 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 133 * k + 1 ∧ ¬ d ∣ 133 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (133 * k + 1).Prime ∧ (133 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hroot : ∀ x : ℚ, (134 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 134 * k + 1 ∧ ¬ d ∣ 134 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (134 * k + 1).Prime ∧ (134 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hroot : ∀ x : ℚ, (135 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 135 * k + 1 ∧ ¬ d ∣ 135 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (135 * k + 1).Prime ∧ (135 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hroot : ∀ x : ℚ, (136 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 136 * k + 1 ∧ ¬ d ∣ 136 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (136 * k + 1).Prime ∧ (136 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hroot : ∀ x : ℚ, (137 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 137 * k + 1 ∧ ¬ d ∣ 137 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (137 * k + 1).Prime ∧ (137 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hroot : ∀ x : ℚ, (138 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 138 * k + 1 ∧ ¬ d ∣ 138 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (138 * k + 1).Prime ∧ (138 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hroot : ∀ x : ℚ, (139 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 139 * k + 1 ∧ ¬ d ∣ 139 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (139 * k + 1).Prime ∧ (139 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hroot : ∀ x : ℚ, (140 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 140 * k + 1 ∧ ¬ d ∣ 140 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (140 * k + 1).Prime ∧ (140 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hroot : ∀ x : ℚ, (141 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 141 * k + 1 ∧ ¬ d ∣ 141 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (141 * k + 1).Prime ∧ (141 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hroot : ∀ x : ℚ, (142 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 142 * k + 1 ∧ ¬ d ∣ 142 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (142 * k + 1).Prime ∧ (142 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hroot : ∀ x : ℚ, (143 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 143 * k + 1 ∧ ¬ d ∣ 143 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (143 * k + 1).Prime ∧ (143 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 13))
private theorem exists_144 (hroot : ∀ x : ℚ, (144 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 144 * k + 1 ∧ ¬ d ∣ 144 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (144 * k + 1).Prime ∧ (144 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hroot : ∀ x : ℚ, (145 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 145 * k + 1 ∧ ¬ d ∣ 145 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (145 * k + 1).Prime ∧ (145 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hroot : ∀ x : ℚ, (146 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 146 * k + 1 ∧ ¬ d ∣ 146 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (146 * k + 1).Prime ∧ (146 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hroot : ∀ x : ℚ, (147 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 147 * k + 1 ∧ ¬ d ∣ 147 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (147 * k + 1).Prime ∧ (147 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hroot : ∀ x : ℚ, (148 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 148 * k + 1 ∧ ¬ d ∣ 148 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (148 * k + 1).Prime ∧ (148 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hroot : ∀ x : ℚ, (149 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 149 * k + 1 ∧ ¬ d ∣ 149 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (149 * k + 1).Prime ∧ (149 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hroot : ∀ x : ℚ, (150 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 150 * k + 1 ∧ ¬ d ∣ 150 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (150 * k + 1).Prime ∧ (150 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (hroot : ∀ x : ℚ, (151 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 151 * k + 1 ∧ ¬ d ∣ 151 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (151 * k + 1).Prime ∧ (151 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hroot : ∀ x : ℚ, (152 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 152 * k + 1 ∧ ¬ d ∣ 152 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (152 * k + 1).Prime ∧ (152 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hroot : ∀ x : ℚ, (153 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 153 * k + 1 ∧ ¬ d ∣ 153 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (153 * k + 1).Prime ∧ (153 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hroot : ∀ x : ℚ, (154 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 154 * k + 1 ∧ ¬ d ∣ 154 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (154 * k + 1).Prime ∧ (154 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hroot : ∀ x : ℚ, (155 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 155 * k + 1 ∧ ¬ d ∣ 155 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (155 * k + 1).Prime ∧ (155 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hroot : ∀ x : ℚ, (156 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 156 * k + 1 ∧ ¬ d ∣ 156 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (156 * k + 1).Prime ∧ (156 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hroot : ∀ x : ℚ, (157 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 157 * k + 1 ∧ ¬ d ∣ 157 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (157 * k + 1).Prime ∧ (157 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hroot : ∀ x : ℚ, (158 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 158 * k + 1 ∧ ¬ d ∣ 158 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (158 * k + 1).Prime ∧ (158 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hroot : ∀ x : ℚ, (159 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 159 * k + 1 ∧ ¬ d ∣ 159 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (159 * k + 1).Prime ∧ (159 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hroot : ∀ x : ℚ, (160 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 160 * k + 1 ∧ ¬ d ∣ 160 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (160 * k + 1).Prime ∧ (160 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (hroot : ∀ x : ℚ, (161 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 161 * k + 1 ∧ ¬ d ∣ 161 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (161 * k + 1).Prime ∧ (161 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hroot : ∀ x : ℚ, (162 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 162 * k + 1 ∧ ¬ d ∣ 162 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (162 * k + 1).Prime ∧ (162 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hroot : ∀ x : ℚ, (163 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 163 * k + 1 ∧ ¬ d ∣ 163 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (163 * k + 1).Prime ∧ (163 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hroot : ∀ x : ℚ, (164 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 164 * k + 1 ∧ ¬ d ∣ 164 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (164 * k + 1).Prime ∧ (164 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hroot : ∀ x : ℚ, (165 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 165 * k + 1 ∧ ¬ d ∣ 165 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (165 * k + 1).Prime ∧ (165 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hroot : ∀ x : ℚ, (166 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 166 * k + 1 ∧ ¬ d ∣ 166 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (166 * k + 1).Prime ∧ (166 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hroot : ∀ x : ℚ, (167 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 167 * k + 1 ∧ ¬ d ∣ 167 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (167 * k + 1).Prime ∧ (167 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨144, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hroot : ∀ x : ℚ, (168 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 168 * k + 1 ∧ ¬ d ∣ 168 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (168 * k + 1).Prime ∧ (168 * k ^ 2 + 2 * k - 1).Prime := by
  exact absurd (by norm_num) (hroot (1 / 14))
private theorem exists_169 (hroot : ∀ x : ℚ, (169 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 169 * k + 1 ∧ ¬ d ∣ 169 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (169 * k + 1).Prime ∧ (169 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hroot : ∀ x : ℚ, (170 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 170 * k + 1 ∧ ¬ d ∣ 170 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (170 * k + 1).Prime ∧ (170 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hroot : ∀ x : ℚ, (171 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 171 * k + 1 ∧ ¬ d ∣ 171 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (171 * k + 1).Prime ∧ (171 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hroot : ∀ x : ℚ, (172 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 172 * k + 1 ∧ ¬ d ∣ 172 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (172 * k + 1).Prime ∧ (172 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hroot : ∀ x : ℚ, (173 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 173 * k + 1 ∧ ¬ d ∣ 173 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (173 * k + 1).Prime ∧ (173 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hroot : ∀ x : ℚ, (174 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 174 * k + 1 ∧ ¬ d ∣ 174 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (174 * k + 1).Prime ∧ (174 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hroot : ∀ x : ℚ, (175 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 175 * k + 1 ∧ ¬ d ∣ 175 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (175 * k + 1).Prime ∧ (175 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hroot : ∀ x : ℚ, (176 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 176 * k + 1 ∧ ¬ d ∣ 176 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (176 * k + 1).Prime ∧ (176 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hroot : ∀ x : ℚ, (177 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 177 * k + 1 ∧ ¬ d ∣ 177 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (177 * k + 1).Prime ∧ (177 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (hroot : ∀ x : ℚ, (178 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 178 * k + 1 ∧ ¬ d ∣ 178 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (178 * k + 1).Prime ∧ (178 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hroot : ∀ x : ℚ, (179 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 179 * k + 1 ∧ ¬ d ∣ 179 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (179 * k + 1).Prime ∧ (179 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hroot : ∀ x : ℚ, (180 : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (_hadm : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ 180 * k + 1 ∧ ¬ d ∣ 180 * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (180 * k + 1).Prime ∧ (180 * k ^ 2 + 2 * k - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_31_55 (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 55) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  interval_cases n
  · exact exists_31 h0 h1
  · exact exists_32 h0 h1
  · exact exists_33 h0 h1
  · exact exists_34 h0 h1
  · exact exists_35 h0 h1
  · exact exists_36 h0 h1
  · exact exists_37 h0 h1
  · exact exists_38 h0 h1
  · exact exists_39 h0 h1
  · exact exists_40 h0 h1
  · exact exists_41 h0 h1
  · exact exists_42 h0 h1
  · exact exists_43 h0 h1
  · exact exists_44 h0 h1
  · exact exists_45 h0 h1
  · exact exists_46 h0 h1
  · exact exists_47 h0 h1
  · exact exists_48 h0 h1
  · exact exists_49 h0 h1
  · exact exists_50 h0 h1
  · exact exists_51 h0 h1
  · exact exists_52 h0 h1
  · exact exists_53 h0 h1
  · exact exists_54 h0 h1
  · exact exists_55 h0 h1
private theorem block_56_80 (n : ℕ) (hlo : 56 ≤ n) (hhi : n ≤ 80) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  interval_cases n
  · exact exists_56 h0 h1
  · exact exists_57 h0 h1
  · exact exists_58 h0 h1
  · exact exists_59 h0 h1
  · exact exists_60 h0 h1
  · exact exists_61 h0 h1
  · exact exists_62 h0 h1
  · exact exists_63 h0 h1
  · exact exists_64 h0 h1
  · exact exists_65 h0 h1
  · exact exists_66 h0 h1
  · exact exists_67 h0 h1
  · exact exists_68 h0 h1
  · exact exists_69 h0 h1
  · exact exists_70 h0 h1
  · exact exists_71 h0 h1
  · exact exists_72 h0 h1
  · exact exists_73 h0 h1
  · exact exists_74 h0 h1
  · exact exists_75 h0 h1
  · exact exists_76 h0 h1
  · exact exists_77 h0 h1
  · exact exists_78 h0 h1
  · exact exists_79 h0 h1
  · exact exists_80 h0 h1
private theorem block_81_105 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 105) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  interval_cases n
  · exact exists_81 h0 h1
  · exact exists_82 h0 h1
  · exact exists_83 h0 h1
  · exact exists_84 h0 h1
  · exact exists_85 h0 h1
  · exact exists_86 h0 h1
  · exact exists_87 h0 h1
  · exact exists_88 h0 h1
  · exact exists_89 h0 h1
  · exact exists_90 h0 h1
  · exact exists_91 h0 h1
  · exact exists_92 h0 h1
  · exact exists_93 h0 h1
  · exact exists_94 h0 h1
  · exact exists_95 h0 h1
  · exact exists_96 h0 h1
  · exact exists_97 h0 h1
  · exact exists_98 h0 h1
  · exact exists_99 h0 h1
  · exact exists_100 h0 h1
  · exact exists_101 h0 h1
  · exact exists_102 h0 h1
  · exact exists_103 h0 h1
  · exact exists_104 h0 h1
  · exact exists_105 h0 h1
private theorem block_106_130 (n : ℕ) (hlo : 106 ≤ n) (hhi : n ≤ 130) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  interval_cases n
  · exact exists_106 h0 h1
  · exact exists_107 h0 h1
  · exact exists_108 h0 h1
  · exact exists_109 h0 h1
  · exact exists_110 h0 h1
  · exact exists_111 h0 h1
  · exact exists_112 h0 h1
  · exact exists_113 h0 h1
  · exact exists_114 h0 h1
  · exact exists_115 h0 h1
  · exact exists_116 h0 h1
  · exact exists_117 h0 h1
  · exact exists_118 h0 h1
  · exact exists_119 h0 h1
  · exact exists_120 h0 h1
  · exact exists_121 h0 h1
  · exact exists_122 h0 h1
  · exact exists_123 h0 h1
  · exact exists_124 h0 h1
  · exact exists_125 h0 h1
  · exact exists_126 h0 h1
  · exact exists_127 h0 h1
  · exact exists_128 h0 h1
  · exact exists_129 h0 h1
  · exact exists_130 h0 h1
private theorem block_131_155 (n : ℕ) (hlo : 131 ≤ n) (hhi : n ≤ 155) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  interval_cases n
  · exact exists_131 h0 h1
  · exact exists_132 h0 h1
  · exact exists_133 h0 h1
  · exact exists_134 h0 h1
  · exact exists_135 h0 h1
  · exact exists_136 h0 h1
  · exact exists_137 h0 h1
  · exact exists_138 h0 h1
  · exact exists_139 h0 h1
  · exact exists_140 h0 h1
  · exact exists_141 h0 h1
  · exact exists_142 h0 h1
  · exact exists_143 h0 h1
  · exact exists_144 h0 h1
  · exact exists_145 h0 h1
  · exact exists_146 h0 h1
  · exact exists_147 h0 h1
  · exact exists_148 h0 h1
  · exact exists_149 h0 h1
  · exact exists_150 h0 h1
  · exact exists_151 h0 h1
  · exact exists_152 h0 h1
  · exact exists_153 h0 h1
  · exact exists_154 h0 h1
  · exact exists_155 h0 h1
private theorem block_156_180 (n : ℕ) (hlo : 156 ≤ n) (hhi : n ≤ 180) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  interval_cases n
  · exact exists_156 h0 h1
  · exact exists_157 h0 h1
  · exact exists_158 h0 h1
  · exact exists_159 h0 h1
  · exact exists_160 h0 h1
  · exact exists_161 h0 h1
  · exact exists_162 h0 h1
  · exact exists_163 h0 h1
  · exact exists_164 h0 h1
  · exact exists_165 h0 h1
  · exact exists_166 h0 h1
  · exact exists_167 h0 h1
  · exact exists_168 h0 h1
  · exact exists_169 h0 h1
  · exact exists_170 h0 h1
  · exact exists_171 h0 h1
  · exact exists_172 h0 h1
  · exact exists_173 h0 h1
  · exact exists_174 h0 h1
  · exact exists_175 h0 h1
  · exact exists_176 h0 h1
  · exact exists_177 h0 h1
  · exact exists_178 h0 h1
  · exact exists_179 h0 h1
  · exact exists_180 h0 h1

private theorem of_range (n : ℕ) (hlo : 31 ≤ n) (hN : n ≤ 180) (h0 : ∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) (h1 : ∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) :
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime := by
  rcases Nat.lt_or_ge n 56 with h56 | h56
  · exact block_31_55 n hlo (Nat.lt_succ_iff.mp h56) h0 h1
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact block_56_80 n h56 (Nat.lt_succ_iff.mp h81) h0 h1
  rcases Nat.lt_or_ge n 106 with h106 | h106
  · exact block_81_105 n h81 (Nat.lt_succ_iff.mp h106) h0 h1
  rcases Nat.lt_or_ge n 131 with h131 | h131
  · exact block_106_130 n h106 (Nat.lt_succ_iff.mp h131) h0 h1
  rcases Nat.lt_or_ge n 156 with h156 | h156
  · exact block_131_155 n h131 (Nat.lt_succ_iff.mp h156) h0 h1
  exact block_156_180 n h156 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 30 < n → n ≤ 180 → (∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) → (∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) → ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime

def H2 : Prop := ∀ n : ℕ, 180 < n → (∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) → (∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧ ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) → ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 31 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a351494_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 180
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a351494_R1_H2_R1_H2_R1
