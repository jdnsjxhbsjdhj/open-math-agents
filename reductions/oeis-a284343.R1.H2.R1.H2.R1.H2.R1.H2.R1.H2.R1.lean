import OMAReductions.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a284343.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem rep1_751 (hd : ¬ 4 ∣ 751) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_751 (hd : ¬ 4 ∣ 751) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_751 (hd : ¬ 4 ∣ 751) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_751 (hd : ¬ 4 ∣ 751) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 751 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_751 hd, rep2_751 hd, rep3_751 hd⟩
private theorem rep1_752 (hd : ¬ 4 ∣ 752) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_752 (hd : ¬ 4 ∣ 752) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_752 (hd : ¬ 4 ∣ 752) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_752 (hd : ¬ 4 ∣ 752) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 752 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_752 hd, rep2_752 hd, rep3_752 hd⟩
private theorem rep1_753 (hd : ¬ 4 ∣ 753) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_753 (hd : ¬ 4 ∣ 753) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_753 (hd : ¬ 4 ∣ 753) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_753 (hd : ¬ 4 ∣ 753) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 753 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_753 hd, rep2_753 hd, rep3_753 hd⟩
private theorem rep1_754 (hd : ¬ 4 ∣ 754) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 9, 9, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep2_754 (hd : ¬ 4 ∣ 754) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 11, 19, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_754 (hd : ¬ 4 ∣ 754) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_754 (hd : ¬ 4 ∣ 754) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 754 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_754 hd, rep2_754 hd, rep3_754 hd⟩
private theorem rep1_755 (hd : ¬ 4 ∣ 755) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_755 (hd : ¬ 4 ∣ 755) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 17, 21, 3, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_755 (hd : ¬ 4 ∣ 755) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 7, 11, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_755 (hd : ¬ 4 ∣ 755) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 755 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_755 hd, rep2_755 hd, rep3_755 hd⟩
private theorem rep1_756 (hd : ¬ 4 ∣ 756) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_756 (hd : ¬ 4 ∣ 756) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_756 (hd : ¬ 4 ∣ 756) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_756 (hd : ¬ 4 ∣ 756) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 756 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_756 hd, rep2_756 hd, rep3_756 hd⟩
private theorem rep1_757 (hd : ¬ 4 ∣ 757) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 13, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_757 (hd : ¬ 4 ∣ 757) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 8, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_757 (hd : ¬ 4 ∣ 757) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 4, 10, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_757 (hd : ¬ 4 ∣ 757) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 757 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_757 hd, rep2_757 hd, rep3_757 hd⟩
private theorem rep1_758 (hd : ¬ 4 ∣ 758) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_758 (hd : ¬ 4 ∣ 758) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_758 (hd : ¬ 4 ∣ 758) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_758 (hd : ¬ 4 ∣ 758) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 758 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_758 hd, rep2_758 hd, rep3_758 hd⟩
private theorem rep1_759 (hd : ¬ 4 ∣ 759) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_759 (hd : ¬ 4 ∣ 759) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_759 (hd : ¬ 4 ∣ 759) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 19, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_759 (hd : ¬ 4 ∣ 759) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 759 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_759 hd, rep2_759 hd, rep3_759 hd⟩
private theorem rep1_760 (hd : ¬ 4 ∣ 760) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_760 (hd : ¬ 4 ∣ 760) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_760 (hd : ¬ 4 ∣ 760) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_760 (hd : ¬ 4 ∣ 760) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 760 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_760 hd, rep2_760 hd, rep3_760 hd⟩
private theorem rep1_761 (hd : ¬ 4 ∣ 761) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_761 (hd : ¬ 4 ∣ 761) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_761 (hd : ¬ 4 ∣ 761) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_761 (hd : ¬ 4 ∣ 761) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 761 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_761 hd, rep2_761 hd, rep3_761 hd⟩
private theorem rep1_762 (hd : ¬ 4 ∣ 762) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_762 (hd : ¬ 4 ∣ 762) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 19, 19, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_762 (hd : ¬ 4 ∣ 762) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_762 (hd : ¬ 4 ∣ 762) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 762 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_762 hd, rep2_762 hd, rep3_762 hd⟩
private theorem rep1_763 (hd : ¬ 4 ∣ 763) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 20, 1, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_763 (hd : ¬ 4 ∣ 763) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 13, 17, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_763 (hd : ¬ 4 ∣ 763) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 7, 13, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_763 (hd : ¬ 4 ∣ 763) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 763 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_763 hd, rep2_763 hd, rep3_763 hd⟩
private theorem rep1_764 (hd : ¬ 4 ∣ 764) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_764 (hd : ¬ 4 ∣ 764) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_764 (hd : ¬ 4 ∣ 764) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_764 (hd : ¬ 4 ∣ 764) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 764 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_764 hd, rep2_764 hd, rep3_764 hd⟩
private theorem rep1_765 (hd : ¬ 4 ∣ 765) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_765 (hd : ¬ 4 ∣ 765) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_765 (hd : ¬ 4 ∣ 765) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_765 (hd : ¬ 4 ∣ 765) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 765 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_765 hd, rep2_765 hd, rep3_765 hd⟩
private theorem rep1_766 (hd : ¬ 4 ∣ 766) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 14, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_766 (hd : ¬ 4 ∣ 766) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 18, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_766 (hd : ¬ 4 ∣ 766) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 18, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_766 (hd : ¬ 4 ∣ 766) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 766 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_766 hd, rep2_766 hd, rep3_766 hd⟩
private theorem rep1_767 (hd : ¬ 4 ∣ 767) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 19, 9, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_767 (hd : ¬ 4 ∣ 767) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 9, 17, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_767 (hd : ¬ 4 ∣ 767) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 5, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_767 (hd : ¬ 4 ∣ 767) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 767 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_767 hd, rep2_767 hd, rep3_767 hd⟩
private theorem rep1_768 (hd : ¬ 4 ∣ 768) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_768 (hd : ¬ 4 ∣ 768) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_768 (hd : ¬ 4 ∣ 768) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_768 (hd : ¬ 4 ∣ 768) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 768 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_768 hd, rep2_768 hd, rep3_768 hd⟩
private theorem rep1_769 (hd : ¬ 4 ∣ 769) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_769 (hd : ¬ 4 ∣ 769) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_769 (hd : ¬ 4 ∣ 769) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 18, 18, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_769 (hd : ¬ 4 ∣ 769) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 769 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_769 hd, rep2_769 hd, rep3_769 hd⟩
private theorem rep1_770 (hd : ¬ 4 ∣ 770) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_770 (hd : ¬ 4 ∣ 770) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_770 (hd : ¬ 4 ∣ 770) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 18, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_770 (hd : ¬ 4 ∣ 770) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 770 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_770 hd, rep2_770 hd, rep3_770 hd⟩
private theorem rep1_771 (hd : ¬ 4 ∣ 771) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_771 (hd : ¬ 4 ∣ 771) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_771 (hd : ¬ 4 ∣ 771) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_771 (hd : ¬ 4 ∣ 771) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 771 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_771 hd, rep2_771 hd, rep3_771 hd⟩
private theorem rep1_772 (hd : ¬ 4 ∣ 772) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_772 (hd : ¬ 4 ∣ 772) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_772 (hd : ¬ 4 ∣ 772) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_772 (hd : ¬ 4 ∣ 772) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 772 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_772 hd, rep2_772 hd, rep3_772 hd⟩
private theorem rep1_773 (hd : ¬ 4 ∣ 773) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_773 (hd : ¬ 4 ∣ 773) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_773 (hd : ¬ 4 ∣ 773) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_773 (hd : ¬ 4 ∣ 773) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 773 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_773 hd, rep2_773 hd, rep3_773 hd⟩
private theorem rep1_774 (hd : ¬ 4 ∣ 774) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_774 (hd : ¬ 4 ∣ 774) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_774 (hd : ¬ 4 ∣ 774) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_774 (hd : ¬ 4 ∣ 774) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 774 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_774 hd, rep2_774 hd, rep3_774 hd⟩
private theorem rep1_775 (hd : ¬ 4 ∣ 775) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_775 (hd : ¬ 4 ∣ 775) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_775 (hd : ¬ 4 ∣ 775) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 7, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_775 (hd : ¬ 4 ∣ 775) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 775 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_775 hd, rep2_775 hd, rep3_775 hd⟩
private theorem rep1_776 (hd : ¬ 4 ∣ 776) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_776 (hd : ¬ 4 ∣ 776) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_776 (hd : ¬ 4 ∣ 776) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_776 (hd : ¬ 4 ∣ 776) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 776 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_776 hd, rep2_776 hd, rep3_776 hd⟩
private theorem rep1_777 (hd : ¬ 4 ∣ 777) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_777 (hd : ¬ 4 ∣ 777) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_777 (hd : ¬ 4 ∣ 777) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_777 (hd : ¬ 4 ∣ 777) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 777 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_777 hd, rep2_777 hd, rep3_777 hd⟩
private theorem rep1_778 (hd : ¬ 4 ∣ 778) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 19, 20, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_778 (hd : ¬ 4 ∣ 778) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_778 (hd : ¬ 4 ∣ 778) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 13, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_778 (hd : ¬ 4 ∣ 778) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 778 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_778 hd, rep2_778 hd, rep3_778 hd⟩
private theorem rep1_779 (hd : ¬ 4 ∣ 779) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_779 (hd : ¬ 4 ∣ 779) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_779 (hd : ¬ 4 ∣ 779) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_779 (hd : ¬ 4 ∣ 779) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 779 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_779 hd, rep2_779 hd, rep3_779 hd⟩
private theorem rep1_780 (hd : ¬ 4 ∣ 780) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_780 (hd : ¬ 4 ∣ 780) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_780 (hd : ¬ 4 ∣ 780) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_780 (hd : ¬ 4 ∣ 780) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 780 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_780 hd, rep2_780 hd, rep3_780 hd⟩
private theorem rep1_781 (hd : ¬ 4 ∣ 781) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 16, 20, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_781 (hd : ¬ 4 ∣ 781) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 16, 20, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_781 (hd : ¬ 4 ∣ 781) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 16, 20, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_781 (hd : ¬ 4 ∣ 781) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 781 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_781 hd, rep2_781 hd, rep3_781 hd⟩
private theorem rep1_782 (hd : ¬ 4 ∣ 782) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_782 (hd : ¬ 4 ∣ 782) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_782 (hd : ¬ 4 ∣ 782) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_782 (hd : ¬ 4 ∣ 782) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 782 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_782 hd, rep2_782 hd, rep3_782 hd⟩
private theorem rep1_783 (hd : ¬ 4 ∣ 783) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 15, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_783 (hd : ¬ 4 ∣ 783) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_783 (hd : ¬ 4 ∣ 783) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_783 (hd : ¬ 4 ∣ 783) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 783 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_783 hd, rep2_783 hd, rep3_783 hd⟩
private theorem rep1_784 (hd : ¬ 4 ∣ 784) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_784 (hd : ¬ 4 ∣ 784) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_784 (hd : ¬ 4 ∣ 784) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_784 (hd : ¬ 4 ∣ 784) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 784 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_784 hd, rep2_784 hd, rep3_784 hd⟩
private theorem rep1_785 (hd : ¬ 4 ∣ 785) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 21, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_785 (hd : ¬ 4 ∣ 785) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 8, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_785 (hd : ¬ 4 ∣ 785) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_785 (hd : ¬ 4 ∣ 785) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 785 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_785 hd, rep2_785 hd, rep3_785 hd⟩
private theorem rep1_786 (hd : ¬ 4 ∣ 786) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_786 (hd : ¬ 4 ∣ 786) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_786 (hd : ¬ 4 ∣ 786) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_786 (hd : ¬ 4 ∣ 786) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 786 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_786 hd, rep2_786 hd, rep3_786 hd⟩
private theorem rep1_787 (hd : ¬ 4 ∣ 787) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_787 (hd : ¬ 4 ∣ 787) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_787 (hd : ¬ 4 ∣ 787) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_787 (hd : ¬ 4 ∣ 787) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 787 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_787 hd, rep2_787 hd, rep3_787 hd⟩
private theorem rep1_788 (hd : ¬ 4 ∣ 788) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_788 (hd : ¬ 4 ∣ 788) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_788 (hd : ¬ 4 ∣ 788) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_788 (hd : ¬ 4 ∣ 788) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 788 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_788 hd, rep2_788 hd, rep3_788 hd⟩
private theorem rep1_789 (hd : ¬ 4 ∣ 789) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_789 (hd : ¬ 4 ∣ 789) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_789 (hd : ¬ 4 ∣ 789) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_789 (hd : ¬ 4 ∣ 789) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 789 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_789 hd, rep2_789 hd, rep3_789 hd⟩
private theorem rep1_790 (hd : ¬ 4 ∣ 790) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_790 (hd : ¬ 4 ∣ 790) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_790 (hd : ¬ 4 ∣ 790) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_790 (hd : ¬ 4 ∣ 790) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 790 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_790 hd, rep2_790 hd, rep3_790 hd⟩
private theorem rep1_791 (hd : ¬ 4 ∣ 791) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_791 (hd : ¬ 4 ∣ 791) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_791 (hd : ¬ 4 ∣ 791) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_791 (hd : ¬ 4 ∣ 791) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 791 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_791 hd, rep2_791 hd, rep3_791 hd⟩
private theorem rep1_792 (hd : ¬ 4 ∣ 792) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_792 (hd : ¬ 4 ∣ 792) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_792 (hd : ¬ 4 ∣ 792) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_792 (hd : ¬ 4 ∣ 792) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 792 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_792 hd, rep2_792 hd, rep3_792 hd⟩
private theorem rep1_793 (hd : ¬ 4 ∣ 793) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 20, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_793 (hd : ¬ 4 ∣ 793) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 16, 20, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_793 (hd : ¬ 4 ∣ 793) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_793 (hd : ¬ 4 ∣ 793) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 793 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_793 hd, rep2_793 hd, rep3_793 hd⟩
private theorem rep1_794 (hd : ¬ 4 ∣ 794) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 21, 5, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_794 (hd : ¬ 4 ∣ 794) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 1, 9, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_794 (hd : ¬ 4 ∣ 794) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 12, 20, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_794 (hd : ¬ 4 ∣ 794) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 794 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_794 hd, rep2_794 hd, rep3_794 hd⟩
private theorem rep1_795 (hd : ¬ 4 ∣ 795) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_795 (hd : ¬ 4 ∣ 795) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_795 (hd : ¬ 4 ∣ 795) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_795 (hd : ¬ 4 ∣ 795) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 795 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_795 hd, rep2_795 hd, rep3_795 hd⟩
private theorem rep1_796 (hd : ¬ 4 ∣ 796) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_796 (hd : ¬ 4 ∣ 796) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_796 (hd : ¬ 4 ∣ 796) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_796 (hd : ¬ 4 ∣ 796) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 796 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_796 hd, rep2_796 hd, rep3_796 hd⟩
private theorem rep1_797 (hd : ¬ 4 ∣ 797) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_797 (hd : ¬ 4 ∣ 797) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 2, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_797 (hd : ¬ 4 ∣ 797) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 12, 22, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_797 (hd : ¬ 4 ∣ 797) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 797 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_797 hd, rep2_797 hd, rep3_797 hd⟩
private theorem rep1_798 (hd : ¬ 4 ∣ 798) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_798 (hd : ¬ 4 ∣ 798) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_798 (hd : ¬ 4 ∣ 798) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 3, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_798 (hd : ¬ 4 ∣ 798) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 798 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_798 hd, rep2_798 hd, rep3_798 hd⟩
private theorem rep1_799 (hd : ¬ 4 ∣ 799) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_799 (hd : ¬ 4 ∣ 799) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_799 (hd : ¬ 4 ∣ 799) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_799 (hd : ¬ 4 ∣ 799) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 799 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_799 hd, rep2_799 hd, rep3_799 hd⟩
private theorem rep1_800 (hd : ¬ 4 ∣ 800) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_800 (hd : ¬ 4 ∣ 800) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_800 (hd : ¬ 4 ∣ 800) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_800 (hd : ¬ 4 ∣ 800) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 800 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_800 hd, rep2_800 hd, rep3_800 hd⟩
private theorem rep1_801 (hd : ¬ 4 ∣ 801) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_801 (hd : ¬ 4 ∣ 801) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_801 (hd : ¬ 4 ∣ 801) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_801 (hd : ¬ 4 ∣ 801) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 801 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_801 hd, rep2_801 hd, rep3_801 hd⟩
private theorem rep1_802 (hd : ¬ 4 ∣ 802) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_802 (hd : ¬ 4 ∣ 802) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_802 (hd : ¬ 4 ∣ 802) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_802 (hd : ¬ 4 ∣ 802) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 802 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_802 hd, rep2_802 hd, rep3_802 hd⟩
private theorem rep1_803 (hd : ¬ 4 ∣ 803) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_803 (hd : ¬ 4 ∣ 803) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_803 (hd : ¬ 4 ∣ 803) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_803 (hd : ¬ 4 ∣ 803) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 803 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_803 hd, rep2_803 hd, rep3_803 hd⟩
private theorem rep1_804 (hd : ¬ 4 ∣ 804) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_804 (hd : ¬ 4 ∣ 804) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_804 (hd : ¬ 4 ∣ 804) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_804 (hd : ¬ 4 ∣ 804) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 804 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_804 hd, rep2_804 hd, rep3_804 hd⟩
private theorem rep1_805 (hd : ¬ 4 ∣ 805) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_805 (hd : ¬ 4 ∣ 805) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_805 (hd : ¬ 4 ∣ 805) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_805 (hd : ¬ 4 ∣ 805) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 805 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_805 hd, rep2_805 hd, rep3_805 hd⟩
private theorem rep1_806 (hd : ¬ 4 ∣ 806) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 16, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_806 (hd : ¬ 4 ∣ 806) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 18, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_806 (hd : ¬ 4 ∣ 806) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 18, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_806 (hd : ¬ 4 ∣ 806) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 806 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_806 hd, rep2_806 hd, rep3_806 hd⟩
private theorem rep1_807 (hd : ¬ 4 ∣ 807) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_807 (hd : ¬ 4 ∣ 807) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_807 (hd : ¬ 4 ∣ 807) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_807 (hd : ¬ 4 ∣ 807) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 807 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_807 hd, rep2_807 hd, rep3_807 hd⟩
private theorem rep1_808 (hd : ¬ 4 ∣ 808) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_808 (hd : ¬ 4 ∣ 808) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_808 (hd : ¬ 4 ∣ 808) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_808 (hd : ¬ 4 ∣ 808) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 808 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_808 hd, rep2_808 hd, rep3_808 hd⟩
private theorem rep1_809 (hd : ¬ 4 ∣ 809) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_809 (hd : ¬ 4 ∣ 809) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_809 (hd : ¬ 4 ∣ 809) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_809 (hd : ¬ 4 ∣ 809) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 809 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_809 hd, rep2_809 hd, rep3_809 hd⟩
private theorem rep1_810 (hd : ¬ 4 ∣ 810) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_810 (hd : ¬ 4 ∣ 810) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 17, 21, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_810 (hd : ¬ 4 ∣ 810) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 20, 3, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_810 (hd : ¬ 4 ∣ 810) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 810 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_810 hd, rep2_810 hd, rep3_810 hd⟩
private theorem rep1_811 (hd : ¬ 4 ∣ 811) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_811 (hd : ¬ 4 ∣ 811) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_811 (hd : ¬ 4 ∣ 811) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_811 (hd : ¬ 4 ∣ 811) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 811 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_811 hd, rep2_811 hd, rep3_811 hd⟩
private theorem rep1_812 (hd : ¬ 4 ∣ 812) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_812 (hd : ¬ 4 ∣ 812) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_812 (hd : ¬ 4 ∣ 812) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_812 (hd : ¬ 4 ∣ 812) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 812 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_812 hd, rep2_812 hd, rep3_812 hd⟩
private theorem rep1_813 (hd : ¬ 4 ∣ 813) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_813 (hd : ¬ 4 ∣ 813) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_813 (hd : ¬ 4 ∣ 813) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_813 (hd : ¬ 4 ∣ 813) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 813 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_813 hd, rep2_813 hd, rep3_813 hd⟩
private theorem rep1_814 (hd : ¬ 4 ∣ 814) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_814 (hd : ¬ 4 ∣ 814) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_814 (hd : ¬ 4 ∣ 814) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_814 (hd : ¬ 4 ∣ 814) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 814 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_814 hd, rep2_814 hd, rep3_814 hd⟩
private theorem rep1_815 (hd : ¬ 4 ∣ 815) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_815 (hd : ¬ 4 ∣ 815) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 15, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_815 (hd : ¬ 4 ∣ 815) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 19, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_815 (hd : ¬ 4 ∣ 815) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 815 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_815 hd, rep2_815 hd, rep3_815 hd⟩
private theorem rep1_816 (hd : ¬ 4 ∣ 816) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_816 (hd : ¬ 4 ∣ 816) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_816 (hd : ¬ 4 ∣ 816) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_816 (hd : ¬ 4 ∣ 816) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 816 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_816 hd, rep2_816 hd, rep3_816 hd⟩
private theorem rep1_817 (hd : ¬ 4 ∣ 817) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_817 (hd : ¬ 4 ∣ 817) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_817 (hd : ¬ 4 ∣ 817) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_817 (hd : ¬ 4 ∣ 817) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 817 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_817 hd, rep2_817 hd, rep3_817 hd⟩
private theorem rep1_818 (hd : ¬ 4 ∣ 818) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_818 (hd : ¬ 4 ∣ 818) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_818 (hd : ¬ 4 ∣ 818) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_818 (hd : ¬ 4 ∣ 818) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 818 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_818 hd, rep2_818 hd, rep3_818 hd⟩
private theorem rep1_819 (hd : ¬ 4 ∣ 819) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_819 (hd : ¬ 4 ∣ 819) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_819 (hd : ¬ 4 ∣ 819) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_819 (hd : ¬ 4 ∣ 819) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 819 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_819 hd, rep2_819 hd, rep3_819 hd⟩
private theorem rep1_820 (hd : ¬ 4 ∣ 820) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_820 (hd : ¬ 4 ∣ 820) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_820 (hd : ¬ 4 ∣ 820) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_820 (hd : ¬ 4 ∣ 820) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 820 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_820 hd, rep2_820 hd, rep3_820 hd⟩
private theorem rep1_821 (hd : ¬ 4 ∣ 821) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_821 (hd : ¬ 4 ∣ 821) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_821 (hd : ¬ 4 ∣ 821) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_821 (hd : ¬ 4 ∣ 821) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 821 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_821 hd, rep2_821 hd, rep3_821 hd⟩
private theorem rep1_822 (hd : ¬ 4 ∣ 822) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_822 (hd : ¬ 4 ∣ 822) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_822 (hd : ¬ 4 ∣ 822) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_822 (hd : ¬ 4 ∣ 822) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 822 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_822 hd, rep2_822 hd, rep3_822 hd⟩
private theorem rep1_823 (hd : ¬ 4 ∣ 823) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 17, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_823 (hd : ¬ 4 ∣ 823) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 17, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_823 (hd : ¬ 4 ∣ 823) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 13, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_823 (hd : ¬ 4 ∣ 823) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 823 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_823 hd, rep2_823 hd, rep3_823 hd⟩
private theorem rep1_824 (hd : ¬ 4 ∣ 824) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_824 (hd : ¬ 4 ∣ 824) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_824 (hd : ¬ 4 ∣ 824) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_824 (hd : ¬ 4 ∣ 824) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 824 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_824 hd, rep2_824 hd, rep3_824 hd⟩
private theorem rep1_825 (hd : ¬ 4 ∣ 825) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_825 (hd : ¬ 4 ∣ 825) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_825 (hd : ¬ 4 ∣ 825) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_825 (hd : ¬ 4 ∣ 825) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 825 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_825 hd, rep2_825 hd, rep3_825 hd⟩
private theorem rep1_826 (hd : ¬ 4 ∣ 826) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_826 (hd : ¬ 4 ∣ 826) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 13, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_826 (hd : ¬ 4 ∣ 826) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_826 (hd : ¬ 4 ∣ 826) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 826 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_826 hd, rep2_826 hd, rep3_826 hd⟩
private theorem rep1_827 (hd : ¬ 4 ∣ 827) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_827 (hd : ¬ 4 ∣ 827) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_827 (hd : ¬ 4 ∣ 827) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_827 (hd : ¬ 4 ∣ 827) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 827 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_827 hd, rep2_827 hd, rep3_827 hd⟩
private theorem rep1_828 (hd : ¬ 4 ∣ 828) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_828 (hd : ¬ 4 ∣ 828) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_828 (hd : ¬ 4 ∣ 828) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_828 (hd : ¬ 4 ∣ 828) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 828 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_828 hd, rep2_828 hd, rep3_828 hd⟩
private theorem rep1_829 (hd : ¬ 4 ∣ 829) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 10, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_829 (hd : ¬ 4 ∣ 829) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 10, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_829 (hd : ¬ 4 ∣ 829) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_829 (hd : ¬ 4 ∣ 829) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 829 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_829 hd, rep2_829 hd, rep3_829 hd⟩
private theorem rep1_830 (hd : ¬ 4 ∣ 830) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_830 (hd : ¬ 4 ∣ 830) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_830 (hd : ¬ 4 ∣ 830) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_830 (hd : ¬ 4 ∣ 830) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 830 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_830 hd, rep2_830 hd, rep3_830 hd⟩
private theorem rep1_831 (hd : ¬ 4 ∣ 831) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 11, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_831 (hd : ¬ 4 ∣ 831) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_831 (hd : ¬ 4 ∣ 831) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 11, 25, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_831 (hd : ¬ 4 ∣ 831) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 831 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_831 hd, rep2_831 hd, rep3_831 hd⟩
private theorem rep1_832 (hd : ¬ 4 ∣ 832) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_832 (hd : ¬ 4 ∣ 832) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_832 (hd : ¬ 4 ∣ 832) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_832 (hd : ¬ 4 ∣ 832) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 832 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_832 hd, rep2_832 hd, rep3_832 hd⟩
private theorem rep1_833 (hd : ¬ 4 ∣ 833) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_833 (hd : ¬ 4 ∣ 833) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_833 (hd : ¬ 4 ∣ 833) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_833 (hd : ¬ 4 ∣ 833) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 833 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_833 hd, rep2_833 hd, rep3_833 hd⟩
private theorem rep1_834 (hd : ¬ 4 ∣ 834) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_834 (hd : ¬ 4 ∣ 834) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_834 (hd : ¬ 4 ∣ 834) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_834 (hd : ¬ 4 ∣ 834) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 834 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_834 hd, rep2_834 hd, rep3_834 hd⟩
private theorem rep1_835 (hd : ¬ 4 ∣ 835) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 17, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_835 (hd : ¬ 4 ∣ 835) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 5, 13, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_835 (hd : ¬ 4 ∣ 835) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 5, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_835 (hd : ¬ 4 ∣ 835) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 835 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_835 hd, rep2_835 hd, rep3_835 hd⟩
private theorem rep1_836 (hd : ¬ 4 ∣ 836) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_836 (hd : ¬ 4 ∣ 836) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_836 (hd : ¬ 4 ∣ 836) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_836 (hd : ¬ 4 ∣ 836) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 836 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_836 hd, rep2_836 hd, rep3_836 hd⟩
private theorem rep1_837 (hd : ¬ 4 ∣ 837) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_837 (hd : ¬ 4 ∣ 837) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_837 (hd : ¬ 4 ∣ 837) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_837 (hd : ¬ 4 ∣ 837) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 837 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_837 hd, rep2_837 hd, rep3_837 hd⟩
private theorem rep1_838 (hd : ¬ 4 ∣ 838) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_838 (hd : ¬ 4 ∣ 838) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_838 (hd : ¬ 4 ∣ 838) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_838 (hd : ¬ 4 ∣ 838) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 838 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_838 hd, rep2_838 hd, rep3_838 hd⟩
private theorem rep1_839 (hd : ¬ 4 ∣ 839) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_839 (hd : ¬ 4 ∣ 839) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_839 (hd : ¬ 4 ∣ 839) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 9, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_839 (hd : ¬ 4 ∣ 839) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 839 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_839 hd, rep2_839 hd, rep3_839 hd⟩
private theorem rep1_840 (hd : ¬ 4 ∣ 840) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_840 (hd : ¬ 4 ∣ 840) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_840 (hd : ¬ 4 ∣ 840) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_840 (hd : ¬ 4 ∣ 840) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 840 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_840 hd, rep2_840 hd, rep3_840 hd⟩
private theorem rep1_841 (hd : ¬ 4 ∣ 841) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_841 (hd : ¬ 4 ∣ 841) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_841 (hd : ¬ 4 ∣ 841) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_841 (hd : ¬ 4 ∣ 841) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 841 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_841 hd, rep2_841 hd, rep3_841 hd⟩
private theorem rep1_842 (hd : ¬ 4 ∣ 842) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 12, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_842 (hd : ¬ 4 ∣ 842) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 9, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_842 (hd : ¬ 4 ∣ 842) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_842 (hd : ¬ 4 ∣ 842) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 842 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_842 hd, rep2_842 hd, rep3_842 hd⟩
private theorem rep1_843 (hd : ¬ 4 ∣ 843) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_843 (hd : ¬ 4 ∣ 843) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_843 (hd : ¬ 4 ∣ 843) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_843 (hd : ¬ 4 ∣ 843) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 843 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_843 hd, rep2_843 hd, rep3_843 hd⟩
private theorem rep1_844 (hd : ¬ 4 ∣ 844) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_844 (hd : ¬ 4 ∣ 844) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_844 (hd : ¬ 4 ∣ 844) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_844 (hd : ¬ 4 ∣ 844) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 844 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_844 hd, rep2_844 hd, rep3_844 hd⟩
private theorem rep1_845 (hd : ¬ 4 ∣ 845) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 12, 16, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_845 (hd : ¬ 4 ∣ 845) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 0, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_845 (hd : ¬ 4 ∣ 845) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 18, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_845 (hd : ¬ 4 ∣ 845) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 845 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_845 hd, rep2_845 hd, rep3_845 hd⟩
private theorem rep1_846 (hd : ¬ 4 ∣ 846) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_846 (hd : ¬ 4 ∣ 846) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_846 (hd : ¬ 4 ∣ 846) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_846 (hd : ¬ 4 ∣ 846) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 846 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_846 hd, rep2_846 hd, rep3_846 hd⟩
private theorem rep1_847 (hd : ¬ 4 ∣ 847) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_847 (hd : ¬ 4 ∣ 847) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_847 (hd : ¬ 4 ∣ 847) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 17, 19, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_847 (hd : ¬ 4 ∣ 847) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 847 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_847 hd, rep2_847 hd, rep3_847 hd⟩
private theorem rep1_848 (hd : ¬ 4 ∣ 848) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_848 (hd : ¬ 4 ∣ 848) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_848 (hd : ¬ 4 ∣ 848) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_848 (hd : ¬ 4 ∣ 848) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 848 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_848 hd, rep2_848 hd, rep3_848 hd⟩
private theorem rep1_849 (hd : ¬ 4 ∣ 849) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_849 (hd : ¬ 4 ∣ 849) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_849 (hd : ¬ 4 ∣ 849) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_849 (hd : ¬ 4 ∣ 849) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 849 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_849 hd, rep2_849 hd, rep3_849 hd⟩
private theorem rep1_850 (hd : ¬ 4 ∣ 850) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_850 (hd : ¬ 4 ∣ 850) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_850 (hd : ¬ 4 ∣ 850) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_850 (hd : ¬ 4 ∣ 850) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 850 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_850 hd, rep2_850 hd, rep3_850 hd⟩
private theorem rep1_851 (hd : ¬ 4 ∣ 851) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 21, 3, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_851 (hd : ¬ 4 ∣ 851) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 5, 9, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_851 (hd : ¬ 4 ∣ 851) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 15, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_851 (hd : ¬ 4 ∣ 851) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 851 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_851 hd, rep2_851 hd, rep3_851 hd⟩
private theorem rep1_852 (hd : ¬ 4 ∣ 852) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_852 (hd : ¬ 4 ∣ 852) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_852 (hd : ¬ 4 ∣ 852) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_852 (hd : ¬ 4 ∣ 852) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 852 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_852 hd, rep2_852 hd, rep3_852 hd⟩
private theorem rep1_853 (hd : ¬ 4 ∣ 853) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_853 (hd : ¬ 4 ∣ 853) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_853 (hd : ¬ 4 ∣ 853) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_853 (hd : ¬ 4 ∣ 853) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 853 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_853 hd, rep2_853 hd, rep3_853 hd⟩
private theorem rep1_854 (hd : ¬ 4 ∣ 854) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_854 (hd : ¬ 4 ∣ 854) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 15, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_854 (hd : ¬ 4 ∣ 854) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 10, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_854 (hd : ¬ 4 ∣ 854) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 854 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_854 hd, rep2_854 hd, rep3_854 hd⟩
private theorem rep1_855 (hd : ¬ 4 ∣ 855) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_855 (hd : ¬ 4 ∣ 855) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_855 (hd : ¬ 4 ∣ 855) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 3, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_855 (hd : ¬ 4 ∣ 855) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 855 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_855 hd, rep2_855 hd, rep3_855 hd⟩
private theorem rep1_856 (hd : ¬ 4 ∣ 856) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_856 (hd : ¬ 4 ∣ 856) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_856 (hd : ¬ 4 ∣ 856) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_856 (hd : ¬ 4 ∣ 856) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 856 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_856 hd, rep2_856 hd, rep3_856 hd⟩
private theorem rep1_857 (hd : ¬ 4 ∣ 857) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_857 (hd : ¬ 4 ∣ 857) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_857 (hd : ¬ 4 ∣ 857) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_857 (hd : ¬ 4 ∣ 857) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 857 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_857 hd, rep2_857 hd, rep3_857 hd⟩
private theorem rep1_858 (hd : ¬ 4 ∣ 858) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_858 (hd : ¬ 4 ∣ 858) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 3, 7, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_858 (hd : ¬ 4 ∣ 858) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_858 (hd : ¬ 4 ∣ 858) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 858 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_858 hd, rep2_858 hd, rep3_858 hd⟩
private theorem rep1_859 (hd : ¬ 4 ∣ 859) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_859 (hd : ¬ 4 ∣ 859) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_859 (hd : ¬ 4 ∣ 859) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_859 (hd : ¬ 4 ∣ 859) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 859 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_859 hd, rep2_859 hd, rep3_859 hd⟩
private theorem rep1_860 (hd : ¬ 4 ∣ 860) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_860 (hd : ¬ 4 ∣ 860) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_860 (hd : ¬ 4 ∣ 860) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_860 (hd : ¬ 4 ∣ 860) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 860 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_860 hd, rep2_860 hd, rep3_860 hd⟩
private theorem rep1_861 (hd : ¬ 4 ∣ 861) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_861 (hd : ¬ 4 ∣ 861) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_861 (hd : ¬ 4 ∣ 861) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_861 (hd : ¬ 4 ∣ 861) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 861 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_861 hd, rep2_861 hd, rep3_861 hd⟩
private theorem rep1_862 (hd : ¬ 4 ∣ 862) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_862 (hd : ¬ 4 ∣ 862) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_862 (hd : ¬ 4 ∣ 862) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_862 (hd : ¬ 4 ∣ 862) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 862 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_862 hd, rep2_862 hd, rep3_862 hd⟩
private theorem rep1_863 (hd : ¬ 4 ∣ 863) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 15, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_863 (hd : ¬ 4 ∣ 863) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_863 (hd : ¬ 4 ∣ 863) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 9, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_863 (hd : ¬ 4 ∣ 863) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 863 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_863 hd, rep2_863 hd, rep3_863 hd⟩
private theorem rep1_864 (hd : ¬ 4 ∣ 864) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_864 (hd : ¬ 4 ∣ 864) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_864 (hd : ¬ 4 ∣ 864) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_864 (hd : ¬ 4 ∣ 864) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 864 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_864 hd, rep2_864 hd, rep3_864 hd⟩
private theorem rep1_865 (hd : ¬ 4 ∣ 865) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 11, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_865 (hd : ¬ 4 ∣ 865) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 12, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_865 (hd : ¬ 4 ∣ 865) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_865 (hd : ¬ 4 ∣ 865) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 865 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_865 hd, rep2_865 hd, rep3_865 hd⟩
private theorem rep1_866 (hd : ¬ 4 ∣ 866) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_866 (hd : ¬ 4 ∣ 866) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_866 (hd : ¬ 4 ∣ 866) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 19, 19, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_866 (hd : ¬ 4 ∣ 866) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 866 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_866 hd, rep2_866 hd, rep3_866 hd⟩
private theorem rep1_867 (hd : ¬ 4 ∣ 867) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_867 (hd : ¬ 4 ∣ 867) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_867 (hd : ¬ 4 ∣ 867) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_867 (hd : ¬ 4 ∣ 867) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 867 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_867 hd, rep2_867 hd, rep3_867 hd⟩
private theorem rep1_868 (hd : ¬ 4 ∣ 868) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_868 (hd : ¬ 4 ∣ 868) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_868 (hd : ¬ 4 ∣ 868) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_868 (hd : ¬ 4 ∣ 868) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 868 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_868 hd, rep2_868 hd, rep3_868 hd⟩
private theorem rep1_869 (hd : ¬ 4 ∣ 869) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 20, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_869 (hd : ¬ 4 ∣ 869) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 20, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_869 (hd : ¬ 4 ∣ 869) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 18, 20, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_869 (hd : ¬ 4 ∣ 869) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 869 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_869 hd, rep2_869 hd, rep3_869 hd⟩
private theorem rep1_870 (hd : ¬ 4 ∣ 870) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_870 (hd : ¬ 4 ∣ 870) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_870 (hd : ¬ 4 ∣ 870) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 25, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_870 (hd : ¬ 4 ∣ 870) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 870 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_870 hd, rep2_870 hd, rep3_870 hd⟩
private theorem rep1_871 (hd : ¬ 4 ∣ 871) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_871 (hd : ¬ 4 ∣ 871) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_871 (hd : ¬ 4 ∣ 871) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_871 (hd : ¬ 4 ∣ 871) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 871 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_871 hd, rep2_871 hd, rep3_871 hd⟩
private theorem rep1_872 (hd : ¬ 4 ∣ 872) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_872 (hd : ¬ 4 ∣ 872) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_872 (hd : ¬ 4 ∣ 872) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_872 (hd : ¬ 4 ∣ 872) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 872 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_872 hd, rep2_872 hd, rep3_872 hd⟩
private theorem rep1_873 (hd : ¬ 4 ∣ 873) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_873 (hd : ¬ 4 ∣ 873) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_873 (hd : ¬ 4 ∣ 873) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_873 (hd : ¬ 4 ∣ 873) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 873 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_873 hd, rep2_873 hd, rep3_873 hd⟩
private theorem rep1_874 (hd : ¬ 4 ∣ 874) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 5, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_874 (hd : ¬ 4 ∣ 874) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 13, 17, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_874 (hd : ¬ 4 ∣ 874) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_874 (hd : ¬ 4 ∣ 874) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 874 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_874 hd, rep2_874 hd, rep3_874 hd⟩
private theorem rep1_875 (hd : ¬ 4 ∣ 875) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 9, 27, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_875 (hd : ¬ 4 ∣ 875) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 11, 13, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_875 (hd : ¬ 4 ∣ 875) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 3, 11, 27, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_875 (hd : ¬ 4 ∣ 875) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 875 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_875 hd, rep2_875 hd, rep3_875 hd⟩
private theorem rep1_876 (hd : ¬ 4 ∣ 876) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_876 (hd : ¬ 4 ∣ 876) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_876 (hd : ¬ 4 ∣ 876) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_876 (hd : ¬ 4 ∣ 876) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 876 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_876 hd, rep2_876 hd, rep3_876 hd⟩
private theorem rep1_877 (hd : ¬ 4 ∣ 877) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 8, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_877 (hd : ¬ 4 ∣ 877) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_877 (hd : ¬ 4 ∣ 877) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 26, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_877 (hd : ¬ 4 ∣ 877) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 877 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_877 hd, rep2_877 hd, rep3_877 hd⟩
private theorem rep1_878 (hd : ¬ 4 ∣ 878) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 21, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_878 (hd : ¬ 4 ∣ 878) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_878 (hd : ¬ 4 ∣ 878) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 17, 21, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_878 (hd : ¬ 4 ∣ 878) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 878 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_878 hd, rep2_878 hd, rep3_878 hd⟩
private theorem rep1_879 (hd : ¬ 4 ∣ 879) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_879 (hd : ¬ 4 ∣ 879) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_879 (hd : ¬ 4 ∣ 879) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 26, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_879 (hd : ¬ 4 ∣ 879) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 879 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_879 hd, rep2_879 hd, rep3_879 hd⟩
private theorem rep1_880 (hd : ¬ 4 ∣ 880) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_880 (hd : ¬ 4 ∣ 880) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_880 (hd : ¬ 4 ∣ 880) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_880 (hd : ¬ 4 ∣ 880) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 880 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_880 hd, rep2_880 hd, rep3_880 hd⟩
private theorem rep1_881 (hd : ¬ 4 ∣ 881) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_881 (hd : ¬ 4 ∣ 881) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_881 (hd : ¬ 4 ∣ 881) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 20, 20, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_881 (hd : ¬ 4 ∣ 881) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 881 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_881 hd, rep2_881 hd, rep3_881 hd⟩
private theorem rep1_882 (hd : ¬ 4 ∣ 882) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_882 (hd : ¬ 4 ∣ 882) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_882 (hd : ¬ 4 ∣ 882) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_882 (hd : ¬ 4 ∣ 882) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 882 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_882 hd, rep2_882 hd, rep3_882 hd⟩
private theorem rep1_883 (hd : ¬ 4 ∣ 883) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_883 (hd : ¬ 4 ∣ 883) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_883 (hd : ¬ 4 ∣ 883) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_883 (hd : ¬ 4 ∣ 883) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 883 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_883 hd, rep2_883 hd, rep3_883 hd⟩
private theorem rep1_884 (hd : ¬ 4 ∣ 884) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_884 (hd : ¬ 4 ∣ 884) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_884 (hd : ¬ 4 ∣ 884) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_884 (hd : ¬ 4 ∣ 884) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 884 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_884 hd, rep2_884 hd, rep3_884 hd⟩
private theorem rep1_885 (hd : ¬ 4 ∣ 885) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_885 (hd : ¬ 4 ∣ 885) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_885 (hd : ¬ 4 ∣ 885) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 28, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_885 (hd : ¬ 4 ∣ 885) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 885 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_885 hd, rep2_885 hd, rep3_885 hd⟩
private theorem rep1_886 (hd : ¬ 4 ∣ 886) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_886 (hd : ¬ 4 ∣ 886) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_886 (hd : ¬ 4 ∣ 886) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_886 (hd : ¬ 4 ∣ 886) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 886 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_886 hd, rep2_886 hd, rep3_886 hd⟩
private theorem rep1_887 (hd : ¬ 4 ∣ 887) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 6, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_887 (hd : ¬ 4 ∣ 887) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 21, 21, 1, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_887 (hd : ¬ 4 ∣ 887) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 21, 21, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_887 (hd : ¬ 4 ∣ 887) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 887 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_887 hd, rep2_887 hd, rep3_887 hd⟩
private theorem rep1_888 (hd : ¬ 4 ∣ 888) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_888 (hd : ¬ 4 ∣ 888) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_888 (hd : ¬ 4 ∣ 888) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_888 (hd : ¬ 4 ∣ 888) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 888 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_888 hd, rep2_888 hd, rep3_888 hd⟩
private theorem rep1_889 (hd : ¬ 4 ∣ 889) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 22, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_889 (hd : ¬ 4 ∣ 889) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 22, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_889 (hd : ¬ 4 ∣ 889) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 20, 22, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_889 (hd : ¬ 4 ∣ 889) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 889 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_889 hd, rep2_889 hd, rep3_889 hd⟩
private theorem rep1_890 (hd : ¬ 4 ∣ 890) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 13, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_890 (hd : ¬ 4 ∣ 890) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 21, 21, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_890 (hd : ¬ 4 ∣ 890) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 2, 6, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_890 (hd : ¬ 4 ∣ 890) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 890 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_890 hd, rep2_890 hd, rep3_890 hd⟩
private theorem rep1_891 (hd : ¬ 4 ∣ 891) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_891 (hd : ¬ 4 ∣ 891) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_891 (hd : ¬ 4 ∣ 891) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_891 (hd : ¬ 4 ∣ 891) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 891 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_891 hd, rep2_891 hd, rep3_891 hd⟩
private theorem rep1_892 (hd : ¬ 4 ∣ 892) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_892 (hd : ¬ 4 ∣ 892) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_892 (hd : ¬ 4 ∣ 892) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_892 (hd : ¬ 4 ∣ 892) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 892 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_892 hd, rep2_892 hd, rep3_892 hd⟩
private theorem rep1_893 (hd : ¬ 4 ∣ 893) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 22, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_893 (hd : ¬ 4 ∣ 893) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 22, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_893 (hd : ¬ 4 ∣ 893) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 18, 22, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_893 (hd : ¬ 4 ∣ 893) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 893 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_893 hd, rep2_893 hd, rep3_893 hd⟩
private theorem rep1_894 (hd : ¬ 4 ∣ 894) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_894 (hd : ¬ 4 ∣ 894) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_894 (hd : ¬ 4 ∣ 894) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 29, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_894 (hd : ¬ 4 ∣ 894) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 894 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_894 hd, rep2_894 hd, rep3_894 hd⟩
private theorem rep1_895 (hd : ¬ 4 ∣ 895) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 14, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_895 (hd : ¬ 4 ∣ 895) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_895 (hd : ¬ 4 ∣ 895) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 19, 23, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_895 (hd : ¬ 4 ∣ 895) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 895 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_895 hd, rep2_895 hd, rep3_895 hd⟩
private theorem rep1_896 (hd : ¬ 4 ∣ 896) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_896 (hd : ¬ 4 ∣ 896) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_896 (hd : ¬ 4 ∣ 896) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_896 (hd : ¬ 4 ∣ 896) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 896 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_896 hd, rep2_896 hd, rep3_896 hd⟩
private theorem rep1_897 (hd : ¬ 4 ∣ 897) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 14, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_897 (hd : ¬ 4 ∣ 897) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 20, 22, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_897 (hd : ¬ 4 ∣ 897) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 6, 29, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_897 (hd : ¬ 4 ∣ 897) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 897 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_897 hd, rep2_897 hd, rep3_897 hd⟩
private theorem rep1_898 (hd : ¬ 4 ∣ 898) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_898 (hd : ¬ 4 ∣ 898) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_898 (hd : ¬ 4 ∣ 898) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 21, 21, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_898 (hd : ¬ 4 ∣ 898) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 898 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_898 hd, rep2_898 hd, rep3_898 hd⟩
private theorem rep1_899 (hd : ¬ 4 ∣ 899) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 21, 21, 1, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep2_899 (hd : ¬ 4 ∣ 899) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 3, 9, 28, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_899 (hd : ¬ 4 ∣ 899) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 21, 21, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_899 (hd : ¬ 4 ∣ 899) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 899 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_899 hd, rep2_899 hd, rep3_899 hd⟩
private theorem rep1_900 (hd : ¬ 4 ∣ 900) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_900 (hd : ¬ 4 ∣ 900) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_900 (hd : ¬ 4 ∣ 900) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_900 (hd : ¬ 4 ∣ 900) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 900 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_900 hd, rep2_900 hd, rep3_900 hd⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

def H2 : Prop := ∀ n : ℕ, 900 < n → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
