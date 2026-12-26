import OMAReductions.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a284343.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem rep1_1201 (hd : ¬ 4 ∣ 1201) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1201 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 24, 24, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1201 (hd : ¬ 4 ∣ 1201) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1201 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 24, 24, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1201 (hd : ¬ 4 ∣ 1201) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1201 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 24, 24, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1201 (hd : ¬ 4 ∣ 1201) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1201 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1201 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1201 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1201 hd, rep2_1201 hd, rep3_1201 hd⟩
private theorem rep1_1202 (hd : ¬ 4 ∣ 1202) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1202 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1202 (hd : ¬ 4 ∣ 1202) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1202 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1202 (hd : ¬ 4 ∣ 1202) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1202 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1202 (hd : ¬ 4 ∣ 1202) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1202 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1202 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1202 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1202 hd, rep2_1202 hd, rep3_1202 hd⟩
private theorem rep1_1203 (hd : ¬ 4 ∣ 1203) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1203 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1203 (hd : ¬ 4 ∣ 1203) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1203 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1203 (hd : ¬ 4 ∣ 1203) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1203 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1203 (hd : ¬ 4 ∣ 1203) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1203 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1203 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1203 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1203 hd, rep2_1203 hd, rep3_1203 hd⟩
private theorem rep1_1204 (hd : ¬ 4 ∣ 1204) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1204 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1204 (hd : ¬ 4 ∣ 1204) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1204 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1204 (hd : ¬ 4 ∣ 1204) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1204 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1204 (hd : ¬ 4 ∣ 1204) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1204 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1204 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1204 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1204 hd, rep2_1204 hd, rep3_1204 hd⟩
private theorem rep1_1205 (hd : ¬ 4 ∣ 1205) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1205 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 24, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1205 (hd : ¬ 4 ∣ 1205) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1205 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 24, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1205 (hd : ¬ 4 ∣ 1205) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1205 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 24, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1205 (hd : ¬ 4 ∣ 1205) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1205 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1205 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1205 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1205 hd, rep2_1205 hd, rep3_1205 hd⟩
private theorem rep1_1206 (hd : ¬ 4 ∣ 1206) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1206 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1206 (hd : ¬ 4 ∣ 1206) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1206 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1206 (hd : ¬ 4 ∣ 1206) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1206 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1206 (hd : ¬ 4 ∣ 1206) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1206 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1206 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1206 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1206 hd, rep2_1206 hd, rep3_1206 hd⟩
private theorem rep1_1207 (hd : ¬ 4 ∣ 1207) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1207 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 14, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1207 (hd : ¬ 4 ∣ 1207) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1207 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 11, 31, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1207 (hd : ¬ 4 ∣ 1207) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1207 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 5, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1207 (hd : ¬ 4 ∣ 1207) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1207 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1207 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1207 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1207 hd, rep2_1207 hd, rep3_1207 hd⟩
private theorem rep1_1208 (hd : ¬ 4 ∣ 1208) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1208 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1208 (hd : ¬ 4 ∣ 1208) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1208 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1208 (hd : ¬ 4 ∣ 1208) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1208 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1208 (hd : ¬ 4 ∣ 1208) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1208 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1208 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1208 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1208 hd, rep2_1208 hd, rep3_1208 hd⟩
private theorem rep1_1209 (hd : ¬ 4 ∣ 1209) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1209 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1209 (hd : ¬ 4 ∣ 1209) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1209 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1209 (hd : ¬ 4 ∣ 1209) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1209 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1209 (hd : ¬ 4 ∣ 1209) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1209 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1209 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1209 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1209 hd, rep2_1209 hd, rep3_1209 hd⟩
private theorem rep1_1210 (hd : ¬ 4 ∣ 1210) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1210 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 23, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1210 (hd : ¬ 4 ∣ 1210) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1210 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1210 (hd : ¬ 4 ∣ 1210) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1210 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 20, 24, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1210 (hd : ¬ 4 ∣ 1210) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1210 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1210 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1210 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1210 hd, rep2_1210 hd, rep3_1210 hd⟩
private theorem rep1_1211 (hd : ¬ 4 ∣ 1211) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1211 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 16, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1211 (hd : ¬ 4 ∣ 1211) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1211 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 19, 21, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1211 (hd : ¬ 4 ∣ 1211) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1211 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 15, 21, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1211 (hd : ¬ 4 ∣ 1211) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1211 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1211 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1211 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1211 hd, rep2_1211 hd, rep3_1211 hd⟩
private theorem rep1_1212 (hd : ¬ 4 ∣ 1212) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1212 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1212 (hd : ¬ 4 ∣ 1212) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1212 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1212 (hd : ¬ 4 ∣ 1212) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1212 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1212 (hd : ¬ 4 ∣ 1212) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1212 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1212 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1212 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1212 hd, rep2_1212 hd, rep3_1212 hd⟩
private theorem rep1_1213 (hd : ¬ 4 ∣ 1213) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1213 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 11, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1213 (hd : ¬ 4 ∣ 1213) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1213 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 22, 26, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1213 (hd : ¬ 4 ∣ 1213) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1213 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 22, 26, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1213 (hd : ¬ 4 ∣ 1213) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1213 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1213 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1213 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1213 hd, rep2_1213 hd, rep3_1213 hd⟩
private theorem rep1_1214 (hd : ¬ 4 ∣ 1214) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1214 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 13, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1214 (hd : ¬ 4 ∣ 1214) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1214 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 21, 25, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1214 (hd : ¬ 4 ∣ 1214) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1214 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 21, 25, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1214 (hd : ¬ 4 ∣ 1214) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1214 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1214 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1214 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1214 hd, rep2_1214 hd, rep3_1214 hd⟩
private theorem rep1_1215 (hd : ¬ 4 ∣ 1215) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1215 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 19, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1215 (hd : ¬ 4 ∣ 1215) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1215 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1215 (hd : ¬ 4 ∣ 1215) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1215 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1215 (hd : ¬ 4 ∣ 1215) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1215 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1215 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1215 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1215 hd, rep2_1215 hd, rep3_1215 hd⟩
private theorem rep1_1216 (hd : ¬ 4 ∣ 1216) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1216 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1216 (hd : ¬ 4 ∣ 1216) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1216 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1216 (hd : ¬ 4 ∣ 1216) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1216 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1216 (hd : ¬ 4 ∣ 1216) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1216 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1216 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1216 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1216 hd, rep2_1216 hd, rep3_1216 hd⟩
private theorem rep1_1217 (hd : ¬ 4 ∣ 1217) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1217 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1217 (hd : ¬ 4 ∣ 1217) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1217 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1217 (hd : ¬ 4 ∣ 1217) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1217 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1217 (hd : ¬ 4 ∣ 1217) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1217 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1217 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1217 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1217 hd, rep2_1217 hd, rep3_1217 hd⟩
private theorem rep1_1218 (hd : ¬ 4 ∣ 1218) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1218 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1218 (hd : ¬ 4 ∣ 1218) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1218 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1218 (hd : ¬ 4 ∣ 1218) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1218 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1218 (hd : ¬ 4 ∣ 1218) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1218 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1218 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1218 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1218 hd, rep2_1218 hd, rep3_1218 hd⟩
private theorem rep1_1219 (hd : ¬ 4 ∣ 1219) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1219 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1219 (hd : ¬ 4 ∣ 1219) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1219 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1219 (hd : ¬ 4 ∣ 1219) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1219 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1219 (hd : ¬ 4 ∣ 1219) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1219 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1219 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1219 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1219 hd, rep2_1219 hd, rep3_1219 hd⟩
private theorem rep1_1220 (hd : ¬ 4 ∣ 1220) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1220 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1220 (hd : ¬ 4 ∣ 1220) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1220 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1220 (hd : ¬ 4 ∣ 1220) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1220 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1220 (hd : ¬ 4 ∣ 1220) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1220 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1220 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1220 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1220 hd, rep2_1220 hd, rep3_1220 hd⟩
private theorem rep1_1221 (hd : ¬ 4 ∣ 1221) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1221 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 14, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1221 (hd : ¬ 4 ∣ 1221) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1221 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 8, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1221 (hd : ¬ 4 ∣ 1221) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1221 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 4, 10, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1221 (hd : ¬ 4 ∣ 1221) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1221 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1221 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1221 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1221 hd, rep2_1221 hd, rep3_1221 hd⟩
private theorem rep1_1222 (hd : ¬ 4 ∣ 1222) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1222 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 17, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1222 (hd : ¬ 4 ∣ 1222) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1222 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 10, 16, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1222 (hd : ¬ 4 ∣ 1222) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1222 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 25, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1222 (hd : ¬ 4 ∣ 1222) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1222 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1222 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1222 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1222 hd, rep2_1222 hd, rep3_1222 hd⟩
private theorem rep1_1223 (hd : ¬ 4 ∣ 1223) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1223 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 10, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1223 (hd : ¬ 4 ∣ 1223) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1223 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨7, 15, 25, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1223 (hd : ¬ 4 ∣ 1223) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1223 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 9, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1223 (hd : ¬ 4 ∣ 1223) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1223 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1223 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1223 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1223 hd, rep2_1223 hd, rep3_1223 hd⟩
private theorem rep1_1224 (hd : ¬ 4 ∣ 1224) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1224 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1224 (hd : ¬ 4 ∣ 1224) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1224 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1224 (hd : ¬ 4 ∣ 1224) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1224 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1224 (hd : ¬ 4 ∣ 1224) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1224 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1224 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1224 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1224 hd, rep2_1224 hd, rep3_1224 hd⟩
private theorem rep1_1225 (hd : ¬ 4 ∣ 1225) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1225 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1225 (hd : ¬ 4 ∣ 1225) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1225 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1225 (hd : ¬ 4 ∣ 1225) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1225 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1225 (hd : ¬ 4 ∣ 1225) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1225 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1225 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1225 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1225 hd, rep2_1225 hd, rep3_1225 hd⟩
private theorem rep1_1226 (hd : ¬ 4 ∣ 1226) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1226 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 7, 12, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1226 (hd : ¬ 4 ∣ 1226) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1226 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 21, 25, 12, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1226 (hd : ¬ 4 ∣ 1226) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1226 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1226 (hd : ¬ 4 ∣ 1226) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1226 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1226 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1226 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1226 hd, rep2_1226 hd, rep3_1226 hd⟩
private theorem rep1_1227 (hd : ¬ 4 ∣ 1227) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1227 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1227 (hd : ¬ 4 ∣ 1227) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1227 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1227 (hd : ¬ 4 ∣ 1227) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1227 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1227 (hd : ¬ 4 ∣ 1227) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1227 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1227 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1227 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1227 hd, rep2_1227 hd, rep3_1227 hd⟩
private theorem rep1_1228 (hd : ¬ 4 ∣ 1228) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1228 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1228 (hd : ¬ 4 ∣ 1228) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1228 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1228 (hd : ¬ 4 ∣ 1228) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1228 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1228 (hd : ¬ 4 ∣ 1228) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1228 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1228 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1228 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1228 hd, rep2_1228 hd, rep3_1228 hd⟩
private theorem rep1_1229 (hd : ¬ 4 ∣ 1229) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1229 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1229 (hd : ¬ 4 ∣ 1229) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1229 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 0, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1229 (hd : ¬ 4 ∣ 1229) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1229 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 6, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1229 (hd : ¬ 4 ∣ 1229) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1229 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1229 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1229 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1229 hd, rep2_1229 hd, rep3_1229 hd⟩
private theorem rep1_1230 (hd : ¬ 4 ∣ 1230) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1230 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1230 (hd : ¬ 4 ∣ 1230) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1230 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1230 (hd : ¬ 4 ∣ 1230) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1230 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1230 (hd : ¬ 4 ∣ 1230) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1230 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1230 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1230 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1230 hd, rep2_1230 hd, rep3_1230 hd⟩
private theorem rep1_1231 (hd : ¬ 4 ∣ 1231) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1231 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1231 (hd : ¬ 4 ∣ 1231) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1231 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1231 (hd : ¬ 4 ∣ 1231) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1231 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1231 (hd : ¬ 4 ∣ 1231) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1231 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1231 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1231 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1231 hd, rep2_1231 hd, rep3_1231 hd⟩
private theorem rep1_1232 (hd : ¬ 4 ∣ 1232) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1232 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1232 (hd : ¬ 4 ∣ 1232) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1232 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1232 (hd : ¬ 4 ∣ 1232) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1232 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1232 (hd : ¬ 4 ∣ 1232) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1232 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1232 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1232 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1232 hd, rep2_1232 hd, rep3_1232 hd⟩
private theorem rep1_1233 (hd : ¬ 4 ∣ 1233) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1233 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1233 (hd : ¬ 4 ∣ 1233) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1233 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1233 (hd : ¬ 4 ∣ 1233) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1233 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1233 (hd : ¬ 4 ∣ 1233) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1233 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1233 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1233 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1233 hd, rep2_1233 hd, rep3_1233 hd⟩
private theorem rep1_1234 (hd : ¬ 4 ∣ 1234) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1234 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1234 (hd : ¬ 4 ∣ 1234) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1234 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1234 (hd : ¬ 4 ∣ 1234) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1234 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1234 (hd : ¬ 4 ∣ 1234) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1234 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1234 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1234 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1234 hd, rep2_1234 hd, rep3_1234 hd⟩
private theorem rep1_1235 (hd : ¬ 4 ∣ 1235) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1235 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 9, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1235 (hd : ¬ 4 ∣ 1235) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1235 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 9, 11, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1235 (hd : ¬ 4 ∣ 1235) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1235 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 15, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1235 (hd : ¬ 4 ∣ 1235) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1235 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1235 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1235 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1235 hd, rep2_1235 hd, rep3_1235 hd⟩
private theorem rep1_1236 (hd : ¬ 4 ∣ 1236) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1236 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1236 (hd : ¬ 4 ∣ 1236) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1236 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1236 (hd : ¬ 4 ∣ 1236) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1236 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1236 (hd : ¬ 4 ∣ 1236) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1236 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1236 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1236 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1236 hd, rep2_1236 hd, rep3_1236 hd⟩
private theorem rep1_1237 (hd : ¬ 4 ∣ 1237) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1237 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1237 (hd : ¬ 4 ∣ 1237) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1237 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1237 (hd : ¬ 4 ∣ 1237) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1237 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1237 (hd : ¬ 4 ∣ 1237) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1237 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1237 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1237 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1237 hd, rep2_1237 hd, rep3_1237 hd⟩
private theorem rep1_1238 (hd : ¬ 4 ∣ 1238) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1238 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1238 (hd : ¬ 4 ∣ 1238) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1238 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1238 (hd : ¬ 4 ∣ 1238) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1238 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1238 (hd : ¬ 4 ∣ 1238) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1238 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1238 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1238 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1238 hd, rep2_1238 hd, rep3_1238 hd⟩
private theorem rep1_1239 (hd : ¬ 4 ∣ 1239) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1239 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1239 (hd : ¬ 4 ∣ 1239) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1239 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 21, 25, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1239 (hd : ¬ 4 ∣ 1239) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1239 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 13, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1239 (hd : ¬ 4 ∣ 1239) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1239 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1239 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1239 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1239 hd, rep2_1239 hd, rep3_1239 hd⟩
private theorem rep1_1240 (hd : ¬ 4 ∣ 1240) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1240 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1240 (hd : ¬ 4 ∣ 1240) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1240 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1240 (hd : ¬ 4 ∣ 1240) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1240 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1240 (hd : ¬ 4 ∣ 1240) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1240 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1240 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1240 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1240 hd, rep2_1240 hd, rep3_1240 hd⟩
private theorem rep1_1241 (hd : ¬ 4 ∣ 1241) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1241 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1241 (hd : ¬ 4 ∣ 1241) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1241 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1241 (hd : ¬ 4 ∣ 1241) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1241 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1241 (hd : ¬ 4 ∣ 1241) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1241 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1241 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1241 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1241 hd, rep2_1241 hd, rep3_1241 hd⟩
private theorem rep1_1242 (hd : ¬ 4 ∣ 1242) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1242 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1242 (hd : ¬ 4 ∣ 1242) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1242 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 13, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1242 (hd : ¬ 4 ∣ 1242) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1242 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 16, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1242 (hd : ¬ 4 ∣ 1242) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1242 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1242 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1242 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1242 hd, rep2_1242 hd, rep3_1242 hd⟩
private theorem rep1_1243 (hd : ¬ 4 ∣ 1243) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1243 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1243 (hd : ¬ 4 ∣ 1243) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1243 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1243 (hd : ¬ 4 ∣ 1243) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1243 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1243 (hd : ¬ 4 ∣ 1243) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1243 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1243 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1243 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1243 hd, rep2_1243 hd, rep3_1243 hd⟩
private theorem rep1_1244 (hd : ¬ 4 ∣ 1244) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1244 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1244 (hd : ¬ 4 ∣ 1244) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1244 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1244 (hd : ¬ 4 ∣ 1244) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1244 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1244 (hd : ¬ 4 ∣ 1244) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1244 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1244 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1244 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1244 hd, rep2_1244 hd, rep3_1244 hd⟩
private theorem rep1_1245 (hd : ¬ 4 ∣ 1245) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1245 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1245 (hd : ¬ 4 ∣ 1245) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1245 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1245 (hd : ¬ 4 ∣ 1245) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1245 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1245 (hd : ¬ 4 ∣ 1245) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1245 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1245 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1245 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1245 hd, rep2_1245 hd, rep3_1245 hd⟩
private theorem rep1_1246 (hd : ¬ 4 ∣ 1246) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1246 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1246 (hd : ¬ 4 ∣ 1246) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1246 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1246 (hd : ¬ 4 ∣ 1246) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1246 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1246 (hd : ¬ 4 ∣ 1246) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1246 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1246 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1246 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1246 hd, rep2_1246 hd, rep3_1246 hd⟩
private theorem rep1_1247 (hd : ¬ 4 ∣ 1247) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1247 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 9, 14, 31, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1247 (hd : ¬ 4 ∣ 1247) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1247 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1247 (hd : ¬ 4 ∣ 1247) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1247 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 17, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1247 (hd : ¬ 4 ∣ 1247) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1247 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1247 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1247 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1247 hd, rep2_1247 hd, rep3_1247 hd⟩
private theorem rep1_1248 (hd : ¬ 4 ∣ 1248) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1248 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1248 (hd : ¬ 4 ∣ 1248) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1248 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1248 (hd : ¬ 4 ∣ 1248) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1248 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1248 (hd : ¬ 4 ∣ 1248) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1248 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1248 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1248 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1248 hd, rep2_1248 hd, rep3_1248 hd⟩
private theorem rep1_1249 (hd : ¬ 4 ∣ 1249) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1249 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1249 (hd : ¬ 4 ∣ 1249) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1249 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1249 (hd : ¬ 4 ∣ 1249) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1249 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1249 (hd : ¬ 4 ∣ 1249) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1249 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1249 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1249 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1249 hd, rep2_1249 hd, rep3_1249 hd⟩
private theorem rep1_1250 (hd : ¬ 4 ∣ 1250) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1250 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1250 (hd : ¬ 4 ∣ 1250) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1250 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1250 (hd : ¬ 4 ∣ 1250) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1250 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1250 (hd : ¬ 4 ∣ 1250) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1250 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1250 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1250 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1250 hd, rep2_1250 hd, rep3_1250 hd⟩
private theorem rep1_1251 (hd : ¬ 4 ∣ 1251) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1251 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1251 (hd : ¬ 4 ∣ 1251) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1251 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1251 (hd : ¬ 4 ∣ 1251) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1251 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1251 (hd : ¬ 4 ∣ 1251) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1251 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1251 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1251 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1251 hd, rep2_1251 hd, rep3_1251 hd⟩
private theorem rep1_1252 (hd : ¬ 4 ∣ 1252) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1252 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1252 (hd : ¬ 4 ∣ 1252) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1252 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1252 (hd : ¬ 4 ∣ 1252) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1252 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1252 (hd : ¬ 4 ∣ 1252) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1252 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1252 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1252 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1252 hd, rep2_1252 hd, rep3_1252 hd⟩
private theorem rep1_1253 (hd : ¬ 4 ∣ 1253) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1253 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 24, 26, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1253 (hd : ¬ 4 ∣ 1253) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1253 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 24, 26, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1253 (hd : ¬ 4 ∣ 1253) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1253 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 24, 24, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1253 (hd : ¬ 4 ∣ 1253) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1253 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1253 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1253 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1253 hd, rep2_1253 hd, rep3_1253 hd⟩
private theorem rep1_1254 (hd : ¬ 4 ∣ 1254) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1254 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1254 (hd : ¬ 4 ∣ 1254) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1254 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1254 (hd : ¬ 4 ∣ 1254) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1254 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1254 (hd : ¬ 4 ∣ 1254) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1254 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1254 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1254 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1254 hd, rep2_1254 hd, rep3_1254 hd⟩
private theorem rep1_1255 (hd : ¬ 4 ∣ 1255) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1255 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1255 (hd : ¬ 4 ∣ 1255) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1255 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 23, 25, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1255 (hd : ¬ 4 ∣ 1255) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1255 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 7, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1255 (hd : ¬ 4 ∣ 1255) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1255 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1255 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1255 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1255 hd, rep2_1255 hd, rep3_1255 hd⟩
private theorem rep1_1256 (hd : ¬ 4 ∣ 1256) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1256 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1256 (hd : ¬ 4 ∣ 1256) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1256 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1256 (hd : ¬ 4 ∣ 1256) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1256 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1256 (hd : ¬ 4 ∣ 1256) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1256 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1256 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1256 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1256 hd, rep2_1256 hd, rep3_1256 hd⟩
private theorem rep1_1257 (hd : ¬ 4 ∣ 1257) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1257 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1257 (hd : ¬ 4 ∣ 1257) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1257 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1257 (hd : ¬ 4 ∣ 1257) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1257 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1257 (hd : ¬ 4 ∣ 1257) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1257 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1257 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1257 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1257 hd, rep2_1257 hd, rep3_1257 hd⟩
private theorem rep1_1258 (hd : ¬ 4 ∣ 1258) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1258 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 5, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1258 (hd : ¬ 4 ∣ 1258) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1258 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1258 (hd : ¬ 4 ∣ 1258) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1258 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1258 (hd : ¬ 4 ∣ 1258) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1258 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1258 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1258 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1258 hd, rep2_1258 hd, rep3_1258 hd⟩
private theorem rep1_1259 (hd : ¬ 4 ∣ 1259) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1259 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1259 (hd : ¬ 4 ∣ 1259) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1259 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1259 (hd : ¬ 4 ∣ 1259) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1259 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1259 (hd : ¬ 4 ∣ 1259) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1259 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1259 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1259 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1259 hd, rep2_1259 hd, rep3_1259 hd⟩
private theorem rep1_1260 (hd : ¬ 4 ∣ 1260) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1260 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1260 (hd : ¬ 4 ∣ 1260) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1260 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1260 (hd : ¬ 4 ∣ 1260) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1260 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1260 (hd : ¬ 4 ∣ 1260) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1260 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1260 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1260 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1260 hd, rep2_1260 hd, rep3_1260 hd⟩
private theorem rep1_1261 (hd : ¬ 4 ∣ 1261) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1261 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1261 (hd : ¬ 4 ∣ 1261) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1261 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1261 (hd : ¬ 4 ∣ 1261) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1261 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1261 (hd : ¬ 4 ∣ 1261) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1261 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1261 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1261 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1261 hd, rep2_1261 hd, rep3_1261 hd⟩
private theorem rep1_1262 (hd : ¬ 4 ∣ 1262) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1262 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 19, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1262 (hd : ¬ 4 ∣ 1262) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1262 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 24, 26, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1262 (hd : ¬ 4 ∣ 1262) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1262 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 24, 26, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1262 (hd : ¬ 4 ∣ 1262) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1262 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1262 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1262 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1262 hd, rep2_1262 hd, rep3_1262 hd⟩
private theorem rep1_1263 (hd : ¬ 4 ∣ 1263) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1263 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 15, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1263 (hd : ¬ 4 ∣ 1263) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1263 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1263 (hd : ¬ 4 ∣ 1263) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1263 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 5, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1263 (hd : ¬ 4 ∣ 1263) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1263 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1263 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1263 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1263 hd, rep2_1263 hd, rep3_1263 hd⟩
private theorem rep1_1264 (hd : ¬ 4 ∣ 1264) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1264 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1264 (hd : ¬ 4 ∣ 1264) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1264 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1264 (hd : ¬ 4 ∣ 1264) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1264 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1264 (hd : ¬ 4 ∣ 1264) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1264 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1264 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1264 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1264 hd, rep2_1264 hd, rep3_1264 hd⟩
private theorem rep1_1265 (hd : ¬ 4 ∣ 1265) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1265 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 10, 16, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1265 (hd : ¬ 4 ∣ 1265) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1265 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 8, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1265 (hd : ¬ 4 ∣ 1265) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1265 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 24, 26, 3, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1265 (hd : ¬ 4 ∣ 1265) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1265 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1265 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1265 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1265 hd, rep2_1265 hd, rep3_1265 hd⟩
private theorem rep1_1266 (hd : ¬ 4 ∣ 1266) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1266 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1266 (hd : ¬ 4 ∣ 1266) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1266 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1266 (hd : ¬ 4 ∣ 1266) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1266 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1266 (hd : ¬ 4 ∣ 1266) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1266 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1266 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1266 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1266 hd, rep2_1266 hd, rep3_1266 hd⟩
private theorem rep1_1267 (hd : ¬ 4 ∣ 1267) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1267 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1267 (hd : ¬ 4 ∣ 1267) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1267 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 1, 5, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1267 (hd : ¬ 4 ∣ 1267) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1267 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 11, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1267 (hd : ¬ 4 ∣ 1267) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1267 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1267 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1267 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1267 hd, rep2_1267 hd, rep3_1267 hd⟩
private theorem rep1_1268 (hd : ¬ 4 ∣ 1268) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1268 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1268 (hd : ¬ 4 ∣ 1268) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1268 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1268 (hd : ¬ 4 ∣ 1268) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1268 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1268 (hd : ¬ 4 ∣ 1268) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1268 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1268 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1268 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1268 hd, rep2_1268 hd, rep3_1268 hd⟩
private theorem rep1_1269 (hd : ¬ 4 ∣ 1269) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1269 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1269 (hd : ¬ 4 ∣ 1269) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1269 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1269 (hd : ¬ 4 ∣ 1269) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1269 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1269 (hd : ¬ 4 ∣ 1269) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1269 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1269 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1269 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1269 hd, rep2_1269 hd, rep3_1269 hd⟩
private theorem rep1_1270 (hd : ¬ 4 ∣ 1270) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1270 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 8, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1270 (hd : ¬ 4 ∣ 1270) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1270 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 11, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1270 (hd : ¬ 4 ∣ 1270) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1270 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1270 (hd : ¬ 4 ∣ 1270) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1270 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1270 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1270 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1270 hd, rep2_1270 hd, rep3_1270 hd⟩
private theorem rep1_1271 (hd : ¬ 4 ∣ 1271) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1271 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1271 (hd : ¬ 4 ∣ 1271) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1271 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 27, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1271 (hd : ¬ 4 ∣ 1271) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1271 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 23, 27, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1271 (hd : ¬ 4 ∣ 1271) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1271 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1271 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1271 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1271 hd, rep2_1271 hd, rep3_1271 hd⟩
private theorem rep1_1272 (hd : ¬ 4 ∣ 1272) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1272 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1272 (hd : ¬ 4 ∣ 1272) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1272 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1272 (hd : ¬ 4 ∣ 1272) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1272 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1272 (hd : ¬ 4 ∣ 1272) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1272 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1272 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1272 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1272 hd, rep2_1272 hd, rep3_1272 hd⟩
private theorem rep1_1273 (hd : ¬ 4 ∣ 1273) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1273 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1273 (hd : ¬ 4 ∣ 1273) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1273 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1273 (hd : ¬ 4 ∣ 1273) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1273 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1273 (hd : ¬ 4 ∣ 1273) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1273 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1273 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1273 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1273 hd, rep2_1273 hd, rep3_1273 hd⟩
private theorem rep1_1274 (hd : ¬ 4 ∣ 1274) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1274 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 6, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1274 (hd : ¬ 4 ∣ 1274) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1274 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 23, 27, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1274 (hd : ¬ 4 ∣ 1274) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1274 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 18, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1274 (hd : ¬ 4 ∣ 1274) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1274 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1274 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1274 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1274 hd, rep2_1274 hd, rep3_1274 hd⟩
private theorem rep1_1275 (hd : ¬ 4 ∣ 1275) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1275 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1275 (hd : ¬ 4 ∣ 1275) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1275 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1275 (hd : ¬ 4 ∣ 1275) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1275 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1275 (hd : ¬ 4 ∣ 1275) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1275 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1275 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1275 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1275 hd, rep2_1275 hd, rep3_1275 hd⟩
private theorem rep1_1276 (hd : ¬ 4 ∣ 1276) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1276 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1276 (hd : ¬ 4 ∣ 1276) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1276 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1276 (hd : ¬ 4 ∣ 1276) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1276 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1276 (hd : ¬ 4 ∣ 1276) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1276 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1276 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1276 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1276 hd, rep2_1276 hd, rep3_1276 hd⟩
private theorem rep1_1277 (hd : ¬ 4 ∣ 1277) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1277 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 9, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1277 (hd : ¬ 4 ∣ 1277) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1277 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 18, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1277 (hd : ¬ 4 ∣ 1277) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1277 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 22, 28, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1277 (hd : ¬ 4 ∣ 1277) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1277 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1277 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1277 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1277 hd, rep2_1277 hd, rep3_1277 hd⟩
private theorem rep1_1278 (hd : ¬ 4 ∣ 1278) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1278 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1278 (hd : ¬ 4 ∣ 1278) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1278 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1278 (hd : ¬ 4 ∣ 1278) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1278 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1278 (hd : ¬ 4 ∣ 1278) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1278 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1278 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1278 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1278 hd, rep2_1278 hd, rep3_1278 hd⟩
private theorem rep1_1279 (hd : ¬ 4 ∣ 1279) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1279 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 21, 27, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1279 (hd : ¬ 4 ∣ 1279) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1279 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1279 (hd : ¬ 4 ∣ 1279) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1279 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 19, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1279 (hd : ¬ 4 ∣ 1279) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1279 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1279 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1279 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1279 hd, rep2_1279 hd, rep3_1279 hd⟩
private theorem rep1_1280 (hd : ¬ 4 ∣ 1280) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1280 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1280 (hd : ¬ 4 ∣ 1280) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1280 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1280 (hd : ¬ 4 ∣ 1280) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1280 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1280 (hd : ¬ 4 ∣ 1280) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1280 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1280 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1280 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1280 hd, rep2_1280 hd, rep3_1280 hd⟩
private theorem rep1_1281 (hd : ¬ 4 ∣ 1281) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1281 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 10, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1281 (hd : ¬ 4 ∣ 1281) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1281 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 10, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1281 (hd : ¬ 4 ∣ 1281) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1281 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 6, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1281 (hd : ¬ 4 ∣ 1281) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1281 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1281 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1281 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1281 hd, rep2_1281 hd, rep3_1281 hd⟩
private theorem rep1_1282 (hd : ¬ 4 ∣ 1282) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1282 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1282 (hd : ¬ 4 ∣ 1282) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1282 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1282 (hd : ¬ 4 ∣ 1282) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1282 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1282 (hd : ¬ 4 ∣ 1282) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1282 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1282 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1282 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1282 hd, rep2_1282 hd, rep3_1282 hd⟩
private theorem rep1_1283 (hd : ¬ 4 ∣ 1283) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1283 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1283 (hd : ¬ 4 ∣ 1283) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1283 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1283 (hd : ¬ 4 ∣ 1283) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1283 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 23, 23, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1283 (hd : ¬ 4 ∣ 1283) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1283 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1283 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1283 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1283 hd, rep2_1283 hd, rep3_1283 hd⟩
private theorem rep1_1284 (hd : ¬ 4 ∣ 1284) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1284 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1284 (hd : ¬ 4 ∣ 1284) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1284 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1284 (hd : ¬ 4 ∣ 1284) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1284 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1284 (hd : ¬ 4 ∣ 1284) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1284 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1284 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1284 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1284 hd, rep2_1284 hd, rep3_1284 hd⟩
private theorem rep1_1285 (hd : ¬ 4 ∣ 1285) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1285 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 22, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1285 (hd : ¬ 4 ∣ 1285) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1285 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 22, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1285 (hd : ¬ 4 ∣ 1285) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1285 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1285 (hd : ¬ 4 ∣ 1285) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1285 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1285 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1285 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1285 hd, rep2_1285 hd, rep3_1285 hd⟩
private theorem rep1_1286 (hd : ¬ 4 ∣ 1286) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1286 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1286 (hd : ¬ 4 ∣ 1286) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1286 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1286 (hd : ¬ 4 ∣ 1286) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1286 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 25, 25, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1286 (hd : ¬ 4 ∣ 1286) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1286 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1286 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1286 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1286 hd, rep2_1286 hd, rep3_1286 hd⟩
private theorem rep1_1287 (hd : ¬ 4 ∣ 1287) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1287 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1287 (hd : ¬ 4 ∣ 1287) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1287 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1287 (hd : ¬ 4 ∣ 1287) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1287 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1287 (hd : ¬ 4 ∣ 1287) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1287 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1287 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1287 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1287 hd, rep2_1287 hd, rep3_1287 hd⟩
private theorem rep1_1288 (hd : ¬ 4 ∣ 1288) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1288 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1288 (hd : ¬ 4 ∣ 1288) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1288 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1288 (hd : ¬ 4 ∣ 1288) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1288 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1288 (hd : ¬ 4 ∣ 1288) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1288 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1288 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1288 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1288 hd, rep2_1288 hd, rep3_1288 hd⟩
private theorem rep1_1289 (hd : ¬ 4 ∣ 1289) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1289 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1289 (hd : ¬ 4 ∣ 1289) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1289 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1289 (hd : ¬ 4 ∣ 1289) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1289 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1289 (hd : ¬ 4 ∣ 1289) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1289 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1289 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1289 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1289 hd, rep2_1289 hd, rep3_1289 hd⟩
private theorem rep1_1290 (hd : ¬ 4 ∣ 1290) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1290 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 12, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1290 (hd : ¬ 4 ∣ 1290) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1290 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 25, 25, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1290 (hd : ¬ 4 ∣ 1290) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1290 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1290 (hd : ¬ 4 ∣ 1290) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1290 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1290 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1290 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1290 hd, rep2_1290 hd, rep3_1290 hd⟩
private theorem rep1_1291 (hd : ¬ 4 ∣ 1291) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1291 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1291 (hd : ¬ 4 ∣ 1291) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1291 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1291 (hd : ¬ 4 ∣ 1291) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1291 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1291 (hd : ¬ 4 ∣ 1291) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1291 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1291 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1291 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1291 hd, rep2_1291 hd, rep3_1291 hd⟩
private theorem rep1_1292 (hd : ¬ 4 ∣ 1292) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1292 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1292 (hd : ¬ 4 ∣ 1292) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1292 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1292 (hd : ¬ 4 ∣ 1292) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1292 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1292 (hd : ¬ 4 ∣ 1292) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1292 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1292 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1292 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1292 hd, rep2_1292 hd, rep3_1292 hd⟩
private theorem rep1_1293 (hd : ¬ 4 ∣ 1293) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1293 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 14, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1293 (hd : ¬ 4 ∣ 1293) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1293 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 10, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1293 (hd : ¬ 4 ∣ 1293) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1293 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 14, 30, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1293 (hd : ¬ 4 ∣ 1293) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1293 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1293 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1293 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1293 hd, rep2_1293 hd, rep3_1293 hd⟩
private theorem rep1_1294 (hd : ¬ 4 ∣ 1294) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1294 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1294 (hd : ¬ 4 ∣ 1294) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1294 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1294 (hd : ¬ 4 ∣ 1294) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1294 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1294 (hd : ¬ 4 ∣ 1294) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1294 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1294 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1294 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1294 hd, rep2_1294 hd, rep3_1294 hd⟩
private theorem rep1_1295 (hd : ¬ 4 ∣ 1295) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1295 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1295 (hd : ¬ 4 ∣ 1295) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1295 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1295 (hd : ¬ 4 ∣ 1295) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1295 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1295 (hd : ¬ 4 ∣ 1295) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1295 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1295 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1295 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1295 hd, rep2_1295 hd, rep3_1295 hd⟩
private theorem rep1_1296 (hd : ¬ 4 ∣ 1296) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1296 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1296 (hd : ¬ 4 ∣ 1296) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1296 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1296 (hd : ¬ 4 ∣ 1296) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1296 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1296 (hd : ¬ 4 ∣ 1296) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1296 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1296 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1296 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1296 hd, rep2_1296 hd, rep3_1296 hd⟩
private theorem rep1_1297 (hd : ¬ 4 ∣ 1297) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1297 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1297 (hd : ¬ 4 ∣ 1297) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1297 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1297 (hd : ¬ 4 ∣ 1297) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1297 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1297 (hd : ¬ 4 ∣ 1297) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1297 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1297 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1297 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1297 hd, rep2_1297 hd, rep3_1297 hd⟩
private theorem rep1_1298 (hd : ¬ 4 ∣ 1298) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1298 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1298 (hd : ¬ 4 ∣ 1298) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1298 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1298 (hd : ¬ 4 ∣ 1298) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1298 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1298 (hd : ¬ 4 ∣ 1298) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1298 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1298 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1298 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1298 hd, rep2_1298 hd, rep3_1298 hd⟩
private theorem rep1_1299 (hd : ¬ 4 ∣ 1299) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1299 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1299 (hd : ¬ 4 ∣ 1299) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1299 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1299 (hd : ¬ 4 ∣ 1299) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1299 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1299 (hd : ¬ 4 ∣ 1299) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1299 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1299 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1299 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1299 hd, rep2_1299 hd, rep3_1299 hd⟩
private theorem rep1_1300 (hd : ¬ 4 ∣ 1300) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1300 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1300 (hd : ¬ 4 ∣ 1300) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1300 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1300 (hd : ¬ 4 ∣ 1300) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1300 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1300 (hd : ¬ 4 ∣ 1300) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1300 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1300 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1300 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1300 hd, rep2_1300 hd, rep3_1300 hd⟩
private theorem rep1_1301 (hd : ¬ 4 ∣ 1301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1301 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1301 (hd : ¬ 4 ∣ 1301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1301 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1301 (hd : ¬ 4 ∣ 1301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1301 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1301 (hd : ¬ 4 ∣ 1301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1301 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1301 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1301 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1301 hd, rep2_1301 hd, rep3_1301 hd⟩
private theorem rep1_1302 (hd : ¬ 4 ∣ 1302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1302 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1302 (hd : ¬ 4 ∣ 1302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1302 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1302 (hd : ¬ 4 ∣ 1302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1302 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1302 (hd : ¬ 4 ∣ 1302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1302 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1302 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1302 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1302 hd, rep2_1302 hd, rep3_1302 hd⟩
private theorem rep1_1303 (hd : ¬ 4 ∣ 1303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1303 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 22, 23, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1303 (hd : ¬ 4 ∣ 1303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1303 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 13, 31, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1303 (hd : ¬ 4 ∣ 1303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1303 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 7, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1303 (hd : ¬ 4 ∣ 1303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1303 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1303 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1303 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1303 hd, rep2_1303 hd, rep3_1303 hd⟩
private theorem rep1_1304 (hd : ¬ 4 ∣ 1304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1304 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1304 (hd : ¬ 4 ∣ 1304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1304 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1304 (hd : ¬ 4 ∣ 1304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1304 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1304 (hd : ¬ 4 ∣ 1304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1304 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1304 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1304 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1304 hd, rep2_1304 hd, rep3_1304 hd⟩
private theorem rep1_1305 (hd : ¬ 4 ∣ 1305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1305 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 0, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1305 (hd : ¬ 4 ∣ 1305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1305 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 0, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1305 (hd : ¬ 4 ∣ 1305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1305 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1305 (hd : ¬ 4 ∣ 1305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1305 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1305 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1305 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1305 hd, rep2_1305 hd, rep3_1305 hd⟩
private theorem rep1_1306 (hd : ¬ 4 ∣ 1306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1306 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 25, 26, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1306 (hd : ¬ 4 ∣ 1306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1306 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 19, 23, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1306 (hd : ¬ 4 ∣ 1306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1306 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 12, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1306 (hd : ¬ 4 ∣ 1306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1306 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1306 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1306 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1306 hd, rep2_1306 hd, rep3_1306 hd⟩
private theorem rep1_1307 (hd : ¬ 4 ∣ 1307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1307 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1307 (hd : ¬ 4 ∣ 1307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1307 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1307 (hd : ¬ 4 ∣ 1307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1307 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1307 (hd : ¬ 4 ∣ 1307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1307 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1307 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1307 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1307 hd, rep2_1307 hd, rep3_1307 hd⟩
private theorem rep1_1308 (hd : ¬ 4 ∣ 1308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1308 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1308 (hd : ¬ 4 ∣ 1308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1308 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1308 (hd : ¬ 4 ∣ 1308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1308 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1308 (hd : ¬ 4 ∣ 1308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1308 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1308 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1308 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1308 hd, rep2_1308 hd, rep3_1308 hd⟩
private theorem rep1_1309 (hd : ¬ 4 ∣ 1309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1309 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1309 (hd : ¬ 4 ∣ 1309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1309 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1309 (hd : ¬ 4 ∣ 1309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1309 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1309 (hd : ¬ 4 ∣ 1309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1309 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1309 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1309 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1309 hd, rep2_1309 hd, rep3_1309 hd⟩
private theorem rep1_1310 (hd : ¬ 4 ∣ 1310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1310 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1310 (hd : ¬ 4 ∣ 1310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1310 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 18, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1310 (hd : ¬ 4 ∣ 1310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1310 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 18, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1310 (hd : ¬ 4 ∣ 1310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1310 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1310 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1310 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1310 hd, rep2_1310 hd, rep3_1310 hd⟩
private theorem rep1_1311 (hd : ¬ 4 ∣ 1311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1311 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1311 (hd : ¬ 4 ∣ 1311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1311 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1311 (hd : ¬ 4 ∣ 1311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1311 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 31, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1311 (hd : ¬ 4 ∣ 1311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1311 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1311 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1311 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1311 hd, rep2_1311 hd, rep3_1311 hd⟩
private theorem rep1_1312 (hd : ¬ 4 ∣ 1312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1312 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1312 (hd : ¬ 4 ∣ 1312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1312 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1312 (hd : ¬ 4 ∣ 1312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1312 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1312 (hd : ¬ 4 ∣ 1312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1312 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1312 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1312 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1312 hd, rep2_1312 hd, rep3_1312 hd⟩
private theorem rep1_1313 (hd : ¬ 4 ∣ 1313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1313 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 24, 27, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1313 (hd : ¬ 4 ∣ 1313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1313 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 22, 28, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1313 (hd : ¬ 4 ∣ 1313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1313 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 32, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1313 (hd : ¬ 4 ∣ 1313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1313 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1313 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1313 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1313 hd, rep2_1313 hd, rep3_1313 hd⟩
private theorem rep1_1314 (hd : ¬ 4 ∣ 1314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1314 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1314 (hd : ¬ 4 ∣ 1314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1314 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1314 (hd : ¬ 4 ∣ 1314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1314 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1314 (hd : ¬ 4 ∣ 1314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1314 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1314 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1314 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1314 hd, rep2_1314 hd, rep3_1314 hd⟩
private theorem rep1_1315 (hd : ¬ 4 ∣ 1315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1315 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1315 (hd : ¬ 4 ∣ 1315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1315 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1315 (hd : ¬ 4 ∣ 1315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1315 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 3, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1315 (hd : ¬ 4 ∣ 1315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1315 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1315 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1315 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1315 hd, rep2_1315 hd, rep3_1315 hd⟩
private theorem rep1_1316 (hd : ¬ 4 ∣ 1316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1316 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1316 (hd : ¬ 4 ∣ 1316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1316 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1316 (hd : ¬ 4 ∣ 1316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1316 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1316 (hd : ¬ 4 ∣ 1316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1316 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1316 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1316 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1316 hd, rep2_1316 hd, rep3_1316 hd⟩
private theorem rep1_1317 (hd : ¬ 4 ∣ 1317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1317 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1317 (hd : ¬ 4 ∣ 1317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1317 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1317 (hd : ¬ 4 ∣ 1317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1317 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1317 (hd : ¬ 4 ∣ 1317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1317 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1317 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1317 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1317 hd, rep2_1317 hd, rep3_1317 hd⟩
private theorem rep1_1318 (hd : ¬ 4 ∣ 1318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1318 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1318 (hd : ¬ 4 ∣ 1318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1318 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1318 (hd : ¬ 4 ∣ 1318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1318 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1318 (hd : ¬ 4 ∣ 1318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1318 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1318 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1318 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1318 hd, rep2_1318 hd, rep3_1318 hd⟩
private theorem rep1_1319 (hd : ¬ 4 ∣ 1319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1319 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 19, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1319 (hd : ¬ 4 ∣ 1319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1319 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 19, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1319 (hd : ¬ 4 ∣ 1319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1319 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 9, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1319 (hd : ¬ 4 ∣ 1319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1319 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1319 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1319 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1319 hd, rep2_1319 hd, rep3_1319 hd⟩
private theorem rep1_1320 (hd : ¬ 4 ∣ 1320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1320 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1320 (hd : ¬ 4 ∣ 1320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1320 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1320 (hd : ¬ 4 ∣ 1320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1320 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1320 (hd : ¬ 4 ∣ 1320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1320 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1320 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1320 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1320 hd, rep2_1320 hd, rep3_1320 hd⟩
private theorem rep1_1321 (hd : ¬ 4 ∣ 1321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1321 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 24, 24, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1321 (hd : ¬ 4 ∣ 1321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1321 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 24, 24, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1321 (hd : ¬ 4 ∣ 1321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1321 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 24, 24, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1321 (hd : ¬ 4 ∣ 1321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1321 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1321 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1321 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1321 hd, rep2_1321 hd, rep3_1321 hd⟩
private theorem rep1_1322 (hd : ¬ 4 ∣ 1322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1322 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1322 (hd : ¬ 4 ∣ 1322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1322 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 9, 34, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1322 (hd : ¬ 4 ∣ 1322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1322 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 24, 24, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1322 (hd : ¬ 4 ∣ 1322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1322 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1322 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1322 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1322 hd, rep2_1322 hd, rep3_1322 hd⟩
private theorem rep1_1323 (hd : ¬ 4 ∣ 1323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1323 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1323 (hd : ¬ 4 ∣ 1323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1323 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1323 (hd : ¬ 4 ∣ 1323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1323 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1323 (hd : ¬ 4 ∣ 1323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1323 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1323 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1323 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1323 hd, rep2_1323 hd, rep3_1323 hd⟩
private theorem rep1_1324 (hd : ¬ 4 ∣ 1324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1324 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1324 (hd : ¬ 4 ∣ 1324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1324 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1324 (hd : ¬ 4 ∣ 1324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1324 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1324 (hd : ¬ 4 ∣ 1324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1324 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1324 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1324 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1324 hd, rep2_1324 hd, rep3_1324 hd⟩
private theorem rep1_1325 (hd : ¬ 4 ∣ 1325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1325 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 24, 27, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1325 (hd : ¬ 4 ∣ 1325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1325 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 24, 24, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1325 (hd : ¬ 4 ∣ 1325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1325 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 18, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1325 (hd : ¬ 4 ∣ 1325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1325 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1325 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1325 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1325 hd, rep2_1325 hd, rep3_1325 hd⟩
private theorem rep1_1326 (hd : ¬ 4 ∣ 1326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1326 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1326 (hd : ¬ 4 ∣ 1326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1326 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1326 (hd : ¬ 4 ∣ 1326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1326 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1326 (hd : ¬ 4 ∣ 1326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1326 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1326 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1326 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1326 hd, rep2_1326 hd, rep3_1326 hd⟩
private theorem rep1_1327 (hd : ¬ 4 ∣ 1327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1327 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 14, 31, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1327 (hd : ¬ 4 ∣ 1327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1327 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1327 (hd : ¬ 4 ∣ 1327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1327 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1327 (hd : ¬ 4 ∣ 1327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1327 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1327 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1327 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1327 hd, rep2_1327 hd, rep3_1327 hd⟩
private theorem rep1_1328 (hd : ¬ 4 ∣ 1328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1328 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1328 (hd : ¬ 4 ∣ 1328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1328 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1328 (hd : ¬ 4 ∣ 1328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1328 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1328 (hd : ¬ 4 ∣ 1328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1328 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1328 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1328 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1328 hd, rep2_1328 hd, rep3_1328 hd⟩
private theorem rep1_1329 (hd : ¬ 4 ∣ 1329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1329 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1329 (hd : ¬ 4 ∣ 1329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1329 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1329 (hd : ¬ 4 ∣ 1329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1329 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1329 (hd : ¬ 4 ∣ 1329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1329 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1329 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1329 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1329 hd, rep2_1329 hd, rep3_1329 hd⟩
private theorem rep1_1330 (hd : ¬ 4 ∣ 1330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1330 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 17, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1330 (hd : ¬ 4 ∣ 1330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1330 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1330 (hd : ¬ 4 ∣ 1330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1330 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 20, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1330 (hd : ¬ 4 ∣ 1330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1330 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1330 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1330 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1330 hd, rep2_1330 hd, rep3_1330 hd⟩
private theorem rep1_1331 (hd : ¬ 4 ∣ 1331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1331 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1331 (hd : ¬ 4 ∣ 1331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1331 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1331 (hd : ¬ 4 ∣ 1331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1331 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1331 (hd : ¬ 4 ∣ 1331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1331 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1331 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1331 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1331 hd, rep2_1331 hd, rep3_1331 hd⟩
private theorem rep1_1332 (hd : ¬ 4 ∣ 1332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1332 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1332 (hd : ¬ 4 ∣ 1332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1332 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1332 (hd : ¬ 4 ∣ 1332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1332 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1332 (hd : ¬ 4 ∣ 1332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1332 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1332 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1332 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1332 hd, rep2_1332 hd, rep3_1332 hd⟩
private theorem rep1_1333 (hd : ¬ 4 ∣ 1333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1333 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 19, 22, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1333 (hd : ¬ 4 ∣ 1333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1333 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 20, 20, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1333 (hd : ¬ 4 ∣ 1333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1333 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 22, 26, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1333 (hd : ¬ 4 ∣ 1333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1333 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1333 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1333 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1333 hd, rep2_1333 hd, rep3_1333 hd⟩
private theorem rep1_1334 (hd : ¬ 4 ∣ 1334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1334 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1334 (hd : ¬ 4 ∣ 1334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1334 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1334 (hd : ¬ 4 ∣ 1334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1334 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1334 (hd : ¬ 4 ∣ 1334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1334 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1334 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1334 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1334 hd, rep2_1334 hd, rep3_1334 hd⟩
private theorem rep1_1335 (hd : ¬ 4 ∣ 1335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1335 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1335 (hd : ¬ 4 ∣ 1335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1335 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1335 (hd : ¬ 4 ∣ 1335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1335 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 35, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1335 (hd : ¬ 4 ∣ 1335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1335 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1335 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1335 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1335 hd, rep2_1335 hd, rep3_1335 hd⟩
private theorem rep1_1336 (hd : ¬ 4 ∣ 1336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1336 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1336 (hd : ¬ 4 ∣ 1336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1336 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1336 (hd : ¬ 4 ∣ 1336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1336 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1336 (hd : ¬ 4 ∣ 1336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1336 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1336 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1336 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1336 hd, rep2_1336 hd, rep3_1336 hd⟩
private theorem rep1_1337 (hd : ¬ 4 ∣ 1337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1337 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 18, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1337 (hd : ¬ 4 ∣ 1337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1337 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 6, 14, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1337 (hd : ¬ 4 ∣ 1337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1337 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 12, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1337 (hd : ¬ 4 ∣ 1337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1337 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1337 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1337 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1337 hd, rep2_1337 hd, rep3_1337 hd⟩
private theorem rep1_1338 (hd : ¬ 4 ∣ 1338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1338 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1338 (hd : ¬ 4 ∣ 1338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1338 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 1, 5, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1338 (hd : ¬ 4 ∣ 1338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1338 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 22, 26, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1338 (hd : ¬ 4 ∣ 1338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1338 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1338 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1338 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1338 hd, rep2_1338 hd, rep3_1338 hd⟩
private theorem rep1_1339 (hd : ¬ 4 ∣ 1339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1339 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 8, 35, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1339 (hd : ¬ 4 ∣ 1339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1339 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 3, 5, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1339 (hd : ¬ 4 ∣ 1339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1339 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 9, 15, 32, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1339 (hd : ¬ 4 ∣ 1339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1339 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1339 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1339 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1339 hd, rep2_1339 hd, rep3_1339 hd⟩
private theorem rep1_1340 (hd : ¬ 4 ∣ 1340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1340 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1340 (hd : ¬ 4 ∣ 1340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1340 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1340 (hd : ¬ 4 ∣ 1340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1340 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1340 (hd : ¬ 4 ∣ 1340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1340 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1340 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1340 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1340 hd, rep2_1340 hd, rep3_1340 hd⟩
private theorem rep1_1341 (hd : ¬ 4 ∣ 1341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1341 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 22, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1341 (hd : ¬ 4 ∣ 1341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1341 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 22, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1341 (hd : ¬ 4 ∣ 1341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1341 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 22, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1341 (hd : ¬ 4 ∣ 1341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1341 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1341 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1341 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1341 hd, rep2_1341 hd, rep3_1341 hd⟩
private theorem rep1_1342 (hd : ¬ 4 ∣ 1342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1342 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 6, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1342 (hd : ¬ 4 ∣ 1342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1342 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 10, 12, 33, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_1342 (hd : ¬ 4 ∣ 1342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1342 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 9, 21, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1342 (hd : ¬ 4 ∣ 1342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1342 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1342 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1342 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1342 hd, rep2_1342 hd, rep3_1342 hd⟩
private theorem rep1_1343 (hd : ¬ 4 ∣ 1343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1343 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 18, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1343 (hd : ¬ 4 ∣ 1343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1343 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1343 (hd : ¬ 4 ∣ 1343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1343 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 33, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1343 (hd : ¬ 4 ∣ 1343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1343 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1343 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1343 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1343 hd, rep2_1343 hd, rep3_1343 hd⟩
private theorem rep1_1344 (hd : ¬ 4 ∣ 1344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1344 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1344 (hd : ¬ 4 ∣ 1344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1344 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1344 (hd : ¬ 4 ∣ 1344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1344 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1344 (hd : ¬ 4 ∣ 1344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1344 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1344 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1344 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1344 hd, rep2_1344 hd, rep3_1344 hd⟩
private theorem rep1_1345 (hd : ¬ 4 ∣ 1345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1345 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 6, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_1345 (hd : ¬ 4 ∣ 1345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1345 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 12, 34, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1345 (hd : ¬ 4 ∣ 1345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1345 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 2, 6, 36, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_1345 (hd : ¬ 4 ∣ 1345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1345 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1345 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1345 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1345 hd, rep2_1345 hd, rep3_1345 hd⟩
private theorem rep1_1346 (hd : ¬ 4 ∣ 1346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1346 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1346 (hd : ¬ 4 ∣ 1346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1346 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1346 (hd : ¬ 4 ∣ 1346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1346 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1346 (hd : ¬ 4 ∣ 1346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1346 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1346 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1346 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1346 hd, rep2_1346 hd, rep3_1346 hd⟩
private theorem rep1_1347 (hd : ¬ 4 ∣ 1347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1347 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1347 (hd : ¬ 4 ∣ 1347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1347 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1347 (hd : ¬ 4 ∣ 1347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1347 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1347 (hd : ¬ 4 ∣ 1347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1347 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1347 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1347 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1347 hd, rep2_1347 hd, rep3_1347 hd⟩
private theorem rep1_1348 (hd : ¬ 4 ∣ 1348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1348 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_1348 (hd : ¬ 4 ∣ 1348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1348 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_1348 (hd : ¬ 4 ∣ 1348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1348 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_1348 (hd : ¬ 4 ∣ 1348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1348 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1348 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1348 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1348 hd, rep2_1348 hd, rep3_1348 hd⟩
private theorem rep1_1349 (hd : ¬ 4 ∣ 1349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1349 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1349 (hd : ¬ 4 ∣ 1349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1349 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1349 (hd : ¬ 4 ∣ 1349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1349 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 36, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1349 (hd : ¬ 4 ∣ 1349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1349 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1349 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1349 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1349 hd, rep2_1349 hd, rep3_1349 hd⟩
private theorem rep1_1350 (hd : ¬ 4 ∣ 1350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1350 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_1350 (hd : ¬ 4 ∣ 1350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1350 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_1350 (hd : ¬ 4 ∣ 1350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1350 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 30, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_1350 (hd : ¬ 4 ∣ 1350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1350 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1350 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1350 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_1350 hd, rep2_1350 hd, rep3_1350 hd⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n hlo (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  exact block_1326_1350 n h1326 hN h0

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

def H2 : Prop := ∀ n : ℕ, 1350 < n → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
