import OMAReductions.R_oeis_a284343_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a284343.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1

private theorem rep1_451 (hd : ¬ 4 ∣ 451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_451 (hd : ¬ 4 ∣ 451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_451 (hd : ¬ 4 ∣ 451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_451 (hd : ¬ 4 ∣ 451) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_451 hd, rep2_451 hd, rep3_451 hd⟩
private theorem rep1_452 (hd : ¬ 4 ∣ 452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_452 (hd : ¬ 4 ∣ 452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_452 (hd : ¬ 4 ∣ 452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_452 (hd : ¬ 4 ∣ 452) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_452 hd, rep2_452 hd, rep3_452 hd⟩
private theorem rep1_453 (hd : ¬ 4 ∣ 453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_453 (hd : ¬ 4 ∣ 453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_453 (hd : ¬ 4 ∣ 453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_453 (hd : ¬ 4 ∣ 453) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_453 hd, rep2_453 hd, rep3_453 hd⟩
private theorem rep1_454 (hd : ¬ 4 ∣ 454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_454 (hd : ¬ 4 ∣ 454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_454 (hd : ¬ 4 ∣ 454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_454 (hd : ¬ 4 ∣ 454) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_454 hd, rep2_454 hd, rep3_454 hd⟩
private theorem rep1_455 (hd : ¬ 4 ∣ 455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_455 (hd : ¬ 4 ∣ 455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_455 (hd : ¬ 4 ∣ 455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_455 (hd : ¬ 4 ∣ 455) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_455 hd, rep2_455 hd, rep3_455 hd⟩
private theorem rep1_456 (hd : ¬ 4 ∣ 456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_456 (hd : ¬ 4 ∣ 456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_456 (hd : ¬ 4 ∣ 456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_456 (hd : ¬ 4 ∣ 456) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_456 hd, rep2_456 hd, rep3_456 hd⟩
private theorem rep1_457 (hd : ¬ 4 ∣ 457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_457 (hd : ¬ 4 ∣ 457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_457 (hd : ¬ 4 ∣ 457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_457 (hd : ¬ 4 ∣ 457) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_457 hd, rep2_457 hd, rep3_457 hd⟩
private theorem rep1_458 (hd : ¬ 4 ∣ 458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 13, 12, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_458 (hd : ¬ 4 ∣ 458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 15, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_458 (hd : ¬ 4 ∣ 458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_458 (hd : ¬ 4 ∣ 458) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_458 hd, rep2_458 hd, rep3_458 hd⟩
private theorem rep1_459 (hd : ¬ 4 ∣ 459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_459 (hd : ¬ 4 ∣ 459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_459 (hd : ¬ 4 ∣ 459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_459 (hd : ¬ 4 ∣ 459) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_459 hd, rep2_459 hd, rep3_459 hd⟩
private theorem rep1_460 (hd : ¬ 4 ∣ 460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_460 (hd : ¬ 4 ∣ 460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_460 (hd : ¬ 4 ∣ 460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_460 (hd : ¬ 4 ∣ 460) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_460 hd, rep2_460 hd, rep3_460 hd⟩
private theorem rep1_461 (hd : ¬ 4 ∣ 461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_461 (hd : ¬ 4 ∣ 461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_461 (hd : ¬ 4 ∣ 461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_461 (hd : ¬ 4 ∣ 461) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_461 hd, rep2_461 hd, rep3_461 hd⟩
private theorem rep1_462 (hd : ¬ 4 ∣ 462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_462 (hd : ¬ 4 ∣ 462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_462 (hd : ¬ 4 ∣ 462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_462 (hd : ¬ 4 ∣ 462) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_462 hd, rep2_462 hd, rep3_462 hd⟩
private theorem rep1_463 (hd : ¬ 4 ∣ 463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_463 (hd : ¬ 4 ∣ 463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_463 (hd : ¬ 4 ∣ 463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_463 (hd : ¬ 4 ∣ 463) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_463 hd, rep2_463 hd, rep3_463 hd⟩
private theorem rep1_464 (hd : ¬ 4 ∣ 464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_464 (hd : ¬ 4 ∣ 464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_464 (hd : ¬ 4 ∣ 464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_464 (hd : ¬ 4 ∣ 464) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_464 hd, rep2_464 hd, rep3_464 hd⟩
private theorem rep1_465 (hd : ¬ 4 ∣ 465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 14, 12, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_465 (hd : ¬ 4 ∣ 465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 14, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_465 (hd : ¬ 4 ∣ 465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 4, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_465 (hd : ¬ 4 ∣ 465) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_465 hd, rep2_465 hd, rep3_465 hd⟩
private theorem rep1_466 (hd : ¬ 4 ∣ 466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_466 (hd : ¬ 4 ∣ 466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_466 (hd : ¬ 4 ∣ 466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_466 (hd : ¬ 4 ∣ 466) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_466 hd, rep2_466 hd, rep3_466 hd⟩
private theorem rep1_467 (hd : ¬ 4 ∣ 467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_467 (hd : ¬ 4 ∣ 467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_467 (hd : ¬ 4 ∣ 467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_467 (hd : ¬ 4 ∣ 467) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_467 hd, rep2_467 hd, rep3_467 hd⟩
private theorem rep1_468 (hd : ¬ 4 ∣ 468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_468 (hd : ¬ 4 ∣ 468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_468 (hd : ¬ 4 ∣ 468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_468 (hd : ¬ 4 ∣ 468) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_468 hd, rep2_468 hd, rep3_468 hd⟩
private theorem rep1_469 (hd : ¬ 4 ∣ 469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_469 (hd : ¬ 4 ∣ 469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_469 (hd : ¬ 4 ∣ 469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 4, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_469 (hd : ¬ 4 ∣ 469) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_469 hd, rep2_469 hd, rep3_469 hd⟩
private theorem rep1_470 (hd : ¬ 4 ∣ 470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 9, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_470 (hd : ¬ 4 ∣ 470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_470 (hd : ¬ 4 ∣ 470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_470 (hd : ¬ 4 ∣ 470) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_470 hd, rep2_470 hd, rep3_470 hd⟩
private theorem rep1_471 (hd : ¬ 4 ∣ 471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_471 (hd : ¬ 4 ∣ 471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_471 (hd : ¬ 4 ∣ 471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_471 (hd : ¬ 4 ∣ 471) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_471 hd, rep2_471 hd, rep3_471 hd⟩
private theorem rep1_472 (hd : ¬ 4 ∣ 472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_472 (hd : ¬ 4 ∣ 472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_472 (hd : ¬ 4 ∣ 472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_472 (hd : ¬ 4 ∣ 472) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_472 hd, rep2_472 hd, rep3_472 hd⟩
private theorem rep1_473 (hd : ¬ 4 ∣ 473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_473 (hd : ¬ 4 ∣ 473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_473 (hd : ¬ 4 ∣ 473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_473 (hd : ¬ 4 ∣ 473) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_473 hd, rep2_473 hd, rep3_473 hd⟩
private theorem rep1_474 (hd : ¬ 4 ∣ 474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 5, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_474 (hd : ¬ 4 ∣ 474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 3, 7, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_474 (hd : ¬ 4 ∣ 474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_474 (hd : ¬ 4 ∣ 474) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_474 hd, rep2_474 hd, rep3_474 hd⟩
private theorem rep1_475 (hd : ¬ 4 ∣ 475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_475 (hd : ¬ 4 ∣ 475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_475 (hd : ¬ 4 ∣ 475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_475 (hd : ¬ 4 ∣ 475) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_475 hd, rep2_475 hd, rep3_475 hd⟩
private theorem rep1_476 (hd : ¬ 4 ∣ 476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_476 (hd : ¬ 4 ∣ 476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_476 (hd : ¬ 4 ∣ 476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_476 (hd : ¬ 4 ∣ 476) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_476 hd, rep2_476 hd, rep3_476 hd⟩
private theorem rep1_477 (hd : ¬ 4 ∣ 477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 10, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_477 (hd : ¬ 4 ∣ 477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_477 (hd : ¬ 4 ∣ 477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 2, 8, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_477 (hd : ¬ 4 ∣ 477) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_477 hd, rep2_477 hd, rep3_477 hd⟩
private theorem rep1_478 (hd : ¬ 4 ∣ 478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_478 (hd : ¬ 4 ∣ 478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_478 (hd : ¬ 4 ∣ 478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_478 (hd : ¬ 4 ∣ 478) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_478 hd, rep2_478 hd, rep3_478 hd⟩
private theorem rep1_479 (hd : ¬ 4 ∣ 479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_479 (hd : ¬ 4 ∣ 479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_479 (hd : ¬ 4 ∣ 479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 5, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_479 (hd : ¬ 4 ∣ 479) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_479 hd, rep2_479 hd, rep3_479 hd⟩
private theorem rep1_480 (hd : ¬ 4 ∣ 480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_480 (hd : ¬ 4 ∣ 480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_480 (hd : ¬ 4 ∣ 480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_480 (hd : ¬ 4 ∣ 480) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_480 hd, rep2_480 hd, rep3_480 hd⟩
private theorem rep1_481 (hd : ¬ 4 ∣ 481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 18, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_481 (hd : ¬ 4 ∣ 481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 18, 2, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_481 (hd : ¬ 4 ∣ 481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 14, 16, 5, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_481 (hd : ¬ 4 ∣ 481) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_481 hd, rep2_481 hd, rep3_481 hd⟩
private theorem rep1_482 (hd : ¬ 4 ∣ 482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_482 (hd : ¬ 4 ∣ 482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_482 (hd : ¬ 4 ∣ 482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_482 (hd : ¬ 4 ∣ 482) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_482 hd, rep2_482 hd, rep3_482 hd⟩
private theorem rep1_483 (hd : ¬ 4 ∣ 483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_483 (hd : ¬ 4 ∣ 483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 7, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_483 (hd : ¬ 4 ∣ 483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 13, 12, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_483 (hd : ¬ 4 ∣ 483) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_483 hd, rep2_483 hd, rep3_483 hd⟩
private theorem rep1_484 (hd : ¬ 4 ∣ 484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_484 (hd : ¬ 4 ∣ 484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_484 (hd : ¬ 4 ∣ 484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_484 (hd : ¬ 4 ∣ 484) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_484 hd, rep2_484 hd, rep3_484 hd⟩
private theorem rep1_485 (hd : ¬ 4 ∣ 485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_485 (hd : ¬ 4 ∣ 485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_485 (hd : ¬ 4 ∣ 485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_485 (hd : ¬ 4 ∣ 485) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_485 hd, rep2_485 hd, rep3_485 hd⟩
private theorem rep1_486 (hd : ¬ 4 ∣ 486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_486 (hd : ¬ 4 ∣ 486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_486 (hd : ¬ 4 ∣ 486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_486 (hd : ¬ 4 ∣ 486) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_486 hd, rep2_486 hd, rep3_486 hd⟩
private theorem rep1_487 (hd : ¬ 4 ∣ 487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_487 (hd : ¬ 4 ∣ 487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_487 (hd : ¬ 4 ∣ 487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 1, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_487 (hd : ¬ 4 ∣ 487) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_487 hd, rep2_487 hd, rep3_487 hd⟩
private theorem rep1_488 (hd : ¬ 4 ∣ 488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_488 (hd : ¬ 4 ∣ 488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_488 (hd : ¬ 4 ∣ 488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_488 (hd : ¬ 4 ∣ 488) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_488 hd, rep2_488 hd, rep3_488 hd⟩
private theorem rep1_489 (hd : ¬ 4 ∣ 489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_489 (hd : ¬ 4 ∣ 489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_489 (hd : ¬ 4 ∣ 489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_489 (hd : ¬ 4 ∣ 489) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_489 hd, rep2_489 hd, rep3_489 hd⟩
private theorem rep1_490 (hd : ¬ 4 ∣ 490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_490 (hd : ¬ 4 ∣ 490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_490 (hd : ¬ 4 ∣ 490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_490 (hd : ¬ 4 ∣ 490) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_490 hd, rep2_490 hd, rep3_490 hd⟩
private theorem rep1_491 (hd : ¬ 4 ∣ 491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_491 (hd : ¬ 4 ∣ 491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_491 (hd : ¬ 4 ∣ 491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_491 (hd : ¬ 4 ∣ 491) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_491 hd, rep2_491 hd, rep3_491 hd⟩
private theorem rep1_492 (hd : ¬ 4 ∣ 492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_492 (hd : ¬ 4 ∣ 492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_492 (hd : ¬ 4 ∣ 492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_492 (hd : ¬ 4 ∣ 492) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_492 hd, rep2_492 hd, rep3_492 hd⟩
private theorem rep1_493 (hd : ¬ 4 ∣ 493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 8, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_493 (hd : ¬ 4 ∣ 493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 8, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_493 (hd : ¬ 4 ∣ 493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_493 (hd : ¬ 4 ∣ 493) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_493 hd, rep2_493 hd, rep3_493 hd⟩
private theorem rep1_494 (hd : ¬ 4 ∣ 494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_494 (hd : ¬ 4 ∣ 494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_494 (hd : ¬ 4 ∣ 494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_494 (hd : ¬ 4 ∣ 494) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_494 hd, rep2_494 hd, rep3_494 hd⟩
private theorem rep1_495 (hd : ¬ 4 ∣ 495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_495 (hd : ¬ 4 ∣ 495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_495 (hd : ¬ 4 ∣ 495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_495 (hd : ¬ 4 ∣ 495) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_495 hd, rep2_495 hd, rep3_495 hd⟩
private theorem rep1_496 (hd : ¬ 4 ∣ 496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_496 (hd : ¬ 4 ∣ 496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_496 (hd : ¬ 4 ∣ 496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_496 (hd : ¬ 4 ∣ 496) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_496 hd, rep2_496 hd, rep3_496 hd⟩
private theorem rep1_497 (hd : ¬ 4 ∣ 497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_497 (hd : ¬ 4 ∣ 497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 2, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_497 (hd : ¬ 4 ∣ 497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 6, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_497 (hd : ¬ 4 ∣ 497) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_497 hd, rep2_497 hd, rep3_497 hd⟩
private theorem rep1_498 (hd : ¬ 4 ∣ 498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_498 (hd : ¬ 4 ∣ 498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_498 (hd : ¬ 4 ∣ 498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_498 (hd : ¬ 4 ∣ 498) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_498 hd, rep2_498 hd, rep3_498 hd⟩
private theorem rep1_499 (hd : ¬ 4 ∣ 499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_499 (hd : ¬ 4 ∣ 499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_499 (hd : ¬ 4 ∣ 499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_499 (hd : ¬ 4 ∣ 499) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_499 hd, rep2_499 hd, rep3_499 hd⟩
private theorem rep1_500 (hd : ¬ 4 ∣ 500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_500 (hd : ¬ 4 ∣ 500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_500 (hd : ¬ 4 ∣ 500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_500 (hd : ¬ 4 ∣ 500) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_500 hd, rep2_500 hd, rep3_500 hd⟩
private theorem rep1_501 (hd : ¬ 4 ∣ 501) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_501 (hd : ¬ 4 ∣ 501) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_501 (hd : ¬ 4 ∣ 501) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_501 (hd : ¬ 4 ∣ 501) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_501 hd, rep2_501 hd, rep3_501 hd⟩
private theorem rep1_502 (hd : ¬ 4 ∣ 502) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_502 (hd : ¬ 4 ∣ 502) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_502 (hd : ¬ 4 ∣ 502) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_502 (hd : ¬ 4 ∣ 502) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_502 hd, rep2_502 hd, rep3_502 hd⟩
private theorem rep1_503 (hd : ¬ 4 ∣ 503) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_503 (hd : ¬ 4 ∣ 503) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_503 (hd : ¬ 4 ∣ 503) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 3, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_503 (hd : ¬ 4 ∣ 503) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_503 hd, rep2_503 hd, rep3_503 hd⟩
private theorem rep1_504 (hd : ¬ 4 ∣ 504) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_504 (hd : ¬ 4 ∣ 504) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_504 (hd : ¬ 4 ∣ 504) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_504 (hd : ¬ 4 ∣ 504) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_504 hd, rep2_504 hd, rep3_504 hd⟩
private theorem rep1_505 (hd : ¬ 4 ∣ 505) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_505 (hd : ¬ 4 ∣ 505) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_505 (hd : ¬ 4 ∣ 505) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_505 (hd : ¬ 4 ∣ 505) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_505 hd, rep2_505 hd, rep3_505 hd⟩
private theorem rep1_506 (hd : ¬ 4 ∣ 506) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_506 (hd : ¬ 4 ∣ 506) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_506 (hd : ¬ 4 ∣ 506) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 10, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_506 (hd : ¬ 4 ∣ 506) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_506 hd, rep2_506 hd, rep3_506 hd⟩
private theorem rep1_507 (hd : ¬ 4 ∣ 507) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_507 (hd : ¬ 4 ∣ 507) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_507 (hd : ¬ 4 ∣ 507) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_507 (hd : ¬ 4 ∣ 507) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_507 hd, rep2_507 hd, rep3_507 hd⟩
private theorem rep1_508 (hd : ¬ 4 ∣ 508) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_508 (hd : ¬ 4 ∣ 508) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_508 (hd : ¬ 4 ∣ 508) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_508 (hd : ¬ 4 ∣ 508) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_508 hd, rep2_508 hd, rep3_508 hd⟩
private theorem rep1_509 (hd : ¬ 4 ∣ 509) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 10, 16, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_509 (hd : ¬ 4 ∣ 509) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 8, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_509 (hd : ¬ 4 ∣ 509) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 4, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_509 (hd : ¬ 4 ∣ 509) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_509 hd, rep2_509 hd, rep3_509 hd⟩
private theorem rep1_510 (hd : ¬ 4 ∣ 510) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_510 (hd : ¬ 4 ∣ 510) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_510 (hd : ¬ 4 ∣ 510) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_510 (hd : ¬ 4 ∣ 510) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_510 hd, rep2_510 hd, rep3_510 hd⟩
private theorem rep1_511 (hd : ¬ 4 ∣ 511) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_511 (hd : ¬ 4 ∣ 511) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 13, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_511 (hd : ¬ 4 ∣ 511) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 17, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_511 (hd : ¬ 4 ∣ 511) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_511 hd, rep2_511 hd, rep3_511 hd⟩
private theorem rep1_512 (hd : ¬ 4 ∣ 512) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_512 (hd : ¬ 4 ∣ 512) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_512 (hd : ¬ 4 ∣ 512) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_512 (hd : ¬ 4 ∣ 512) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_512 hd, rep2_512 hd, rep3_512 hd⟩
private theorem rep1_513 (hd : ¬ 4 ∣ 513) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_513 (hd : ¬ 4 ∣ 513) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_513 (hd : ¬ 4 ∣ 513) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_513 (hd : ¬ 4 ∣ 513) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_513 hd, rep2_513 hd, rep3_513 hd⟩
private theorem rep1_514 (hd : ¬ 4 ∣ 514) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_514 (hd : ¬ 4 ∣ 514) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_514 (hd : ¬ 4 ∣ 514) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_514 (hd : ¬ 4 ∣ 514) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_514 hd, rep2_514 hd, rep3_514 hd⟩
private theorem rep1_515 (hd : ¬ 4 ∣ 515) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_515 (hd : ¬ 4 ∣ 515) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_515 (hd : ¬ 4 ∣ 515) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 15, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_515 (hd : ¬ 4 ∣ 515) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_515 hd, rep2_515 hd, rep3_515 hd⟩
private theorem rep1_516 (hd : ¬ 4 ∣ 516) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_516 (hd : ¬ 4 ∣ 516) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_516 (hd : ¬ 4 ∣ 516) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_516 (hd : ¬ 4 ∣ 516) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_516 hd, rep2_516 hd, rep3_516 hd⟩
private theorem rep1_517 (hd : ¬ 4 ∣ 517) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_517 (hd : ¬ 4 ∣ 517) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_517 (hd : ¬ 4 ∣ 517) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_517 (hd : ¬ 4 ∣ 517) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_517 hd, rep2_517 hd, rep3_517 hd⟩
private theorem rep1_518 (hd : ¬ 4 ∣ 518) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 16, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_518 (hd : ¬ 4 ∣ 518) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 15, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_518 (hd : ¬ 4 ∣ 518) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 17, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_518 (hd : ¬ 4 ∣ 518) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_518 hd, rep2_518 hd, rep3_518 hd⟩
private theorem rep1_519 (hd : ¬ 4 ∣ 519) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_519 (hd : ¬ 4 ∣ 519) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_519 (hd : ¬ 4 ∣ 519) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_519 (hd : ¬ 4 ∣ 519) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_519 hd, rep2_519 hd, rep3_519 hd⟩
private theorem rep1_520 (hd : ¬ 4 ∣ 520) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_520 (hd : ¬ 4 ∣ 520) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_520 (hd : ¬ 4 ∣ 520) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_520 (hd : ¬ 4 ∣ 520) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_520 hd, rep2_520 hd, rep3_520 hd⟩
private theorem rep1_521 (hd : ¬ 4 ∣ 521) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_521 (hd : ¬ 4 ∣ 521) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_521 (hd : ¬ 4 ∣ 521) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_521 (hd : ¬ 4 ∣ 521) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_521 hd, rep2_521 hd, rep3_521 hd⟩
private theorem rep1_522 (hd : ¬ 4 ∣ 522) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 12, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_522 (hd : ¬ 4 ∣ 522) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 5, 9, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_522 (hd : ¬ 4 ∣ 522) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 16, 3, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_522 (hd : ¬ 4 ∣ 522) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_522 hd, rep2_522 hd, rep3_522 hd⟩
private theorem rep1_523 (hd : ¬ 4 ∣ 523) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_523 (hd : ¬ 4 ∣ 523) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_523 (hd : ¬ 4 ∣ 523) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_523 (hd : ¬ 4 ∣ 523) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_523 hd, rep2_523 hd, rep3_523 hd⟩
private theorem rep1_524 (hd : ¬ 4 ∣ 524) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_524 (hd : ¬ 4 ∣ 524) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_524 (hd : ¬ 4 ∣ 524) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_524 (hd : ¬ 4 ∣ 524) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_524 hd, rep2_524 hd, rep3_524 hd⟩
private theorem rep1_525 (hd : ¬ 4 ∣ 525) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_525 (hd : ¬ 4 ∣ 525) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_525 (hd : ¬ 4 ∣ 525) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_525 (hd : ¬ 4 ∣ 525) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_525 hd, rep2_525 hd, rep3_525 hd⟩
private theorem rep1_526 (hd : ¬ 4 ∣ 526) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_526 (hd : ¬ 4 ∣ 526) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_526 (hd : ¬ 4 ∣ 526) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_526 (hd : ¬ 4 ∣ 526) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_526 hd, rep2_526 hd, rep3_526 hd⟩
private theorem rep1_527 (hd : ¬ 4 ∣ 527) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_527 (hd : ¬ 4 ∣ 527) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_527 (hd : ¬ 4 ∣ 527) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_527 (hd : ¬ 4 ∣ 527) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_527 hd, rep2_527 hd, rep3_527 hd⟩
private theorem rep1_528 (hd : ¬ 4 ∣ 528) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_528 (hd : ¬ 4 ∣ 528) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_528 (hd : ¬ 4 ∣ 528) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_528 (hd : ¬ 4 ∣ 528) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_528 hd, rep2_528 hd, rep3_528 hd⟩
private theorem rep1_529 (hd : ¬ 4 ∣ 529) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_529 (hd : ¬ 4 ∣ 529) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_529 (hd : ¬ 4 ∣ 529) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_529 (hd : ¬ 4 ∣ 529) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_529 hd, rep2_529 hd, rep3_529 hd⟩
private theorem rep1_530 (hd : ¬ 4 ∣ 530) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 6, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_530 (hd : ¬ 4 ∣ 530) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 9, 17, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_530 (hd : ¬ 4 ∣ 530) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_530 (hd : ¬ 4 ∣ 530) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_530 hd, rep2_530 hd, rep3_530 hd⟩
private theorem rep1_531 (hd : ¬ 4 ∣ 531) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_531 (hd : ¬ 4 ∣ 531) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_531 (hd : ¬ 4 ∣ 531) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_531 (hd : ¬ 4 ∣ 531) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_531 hd, rep2_531 hd, rep3_531 hd⟩
private theorem rep1_532 (hd : ¬ 4 ∣ 532) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_532 (hd : ¬ 4 ∣ 532) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_532 (hd : ¬ 4 ∣ 532) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_532 (hd : ¬ 4 ∣ 532) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_532 hd, rep2_532 hd, rep3_532 hd⟩
private theorem rep1_533 (hd : ¬ 4 ∣ 533) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 6, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_533 (hd : ¬ 4 ∣ 533) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 0, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_533 (hd : ¬ 4 ∣ 533) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 14, 18, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_533 (hd : ¬ 4 ∣ 533) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_533 hd, rep2_533 hd, rep3_533 hd⟩
private theorem rep1_534 (hd : ¬ 4 ∣ 534) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_534 (hd : ¬ 4 ∣ 534) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_534 (hd : ¬ 4 ∣ 534) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_534 (hd : ¬ 4 ∣ 534) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_534 hd, rep2_534 hd, rep3_534 hd⟩
private theorem rep1_535 (hd : ¬ 4 ∣ 535) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_535 (hd : ¬ 4 ∣ 535) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_535 (hd : ¬ 4 ∣ 535) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 5, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_535 (hd : ¬ 4 ∣ 535) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_535 hd, rep2_535 hd, rep3_535 hd⟩
private theorem rep1_536 (hd : ¬ 4 ∣ 536) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_536 (hd : ¬ 4 ∣ 536) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_536 (hd : ¬ 4 ∣ 536) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_536 (hd : ¬ 4 ∣ 536) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_536 hd, rep2_536 hd, rep3_536 hd⟩
private theorem rep1_537 (hd : ¬ 4 ∣ 537) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_537 (hd : ¬ 4 ∣ 537) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_537 (hd : ¬ 4 ∣ 537) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_537 (hd : ¬ 4 ∣ 537) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_537 hd, rep2_537 hd, rep3_537 hd⟩
private theorem rep1_538 (hd : ¬ 4 ∣ 538) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 14, 17, 7, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_538 (hd : ¬ 4 ∣ 538) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_538 (hd : ¬ 4 ∣ 538) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_538 (hd : ¬ 4 ∣ 538) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_538 hd, rep2_538 hd, rep3_538 hd⟩
private theorem rep1_539 (hd : ¬ 4 ∣ 539) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_539 (hd : ¬ 4 ∣ 539) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_539 (hd : ¬ 4 ∣ 539) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_539 (hd : ¬ 4 ∣ 539) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_539 hd, rep2_539 hd, rep3_539 hd⟩
private theorem rep1_540 (hd : ¬ 4 ∣ 540) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_540 (hd : ¬ 4 ∣ 540) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_540 (hd : ¬ 4 ∣ 540) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_540 (hd : ¬ 4 ∣ 540) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_540 hd, rep2_540 hd, rep3_540 hd⟩
private theorem rep1_541 (hd : ¬ 4 ∣ 541) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 18, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_541 (hd : ¬ 4 ∣ 541) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 2, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_541 (hd : ¬ 4 ∣ 541) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 12, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_541 (hd : ¬ 4 ∣ 541) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_541 hd, rep2_541 hd, rep3_541 hd⟩
private theorem rep1_542 (hd : ¬ 4 ∣ 542) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_542 (hd : ¬ 4 ∣ 542) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_542 (hd : ¬ 4 ∣ 542) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_542 (hd : ¬ 4 ∣ 542) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_542 hd, rep2_542 hd, rep3_542 hd⟩
private theorem rep1_543 (hd : ¬ 4 ∣ 543) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_543 (hd : ¬ 4 ∣ 543) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_543 (hd : ¬ 4 ∣ 543) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 3, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_543 (hd : ¬ 4 ∣ 543) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_543 hd, rep2_543 hd, rep3_543 hd⟩
private theorem rep1_544 (hd : ¬ 4 ∣ 544) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_544 (hd : ¬ 4 ∣ 544) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_544 (hd : ¬ 4 ∣ 544) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_544 (hd : ¬ 4 ∣ 544) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_544 hd, rep2_544 hd, rep3_544 hd⟩
private theorem rep1_545 (hd : ¬ 4 ∣ 545) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 0, 0, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep2_545 (hd : ¬ 4 ∣ 545) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 6, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_545 (hd : ¬ 4 ∣ 545) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_545 (hd : ¬ 4 ∣ 545) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_545 hd, rep2_545 hd, rep3_545 hd⟩
private theorem rep1_546 (hd : ¬ 4 ∣ 546) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_546 (hd : ¬ 4 ∣ 546) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_546 (hd : ¬ 4 ∣ 546) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_546 (hd : ¬ 4 ∣ 546) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_546 hd, rep2_546 hd, rep3_546 hd⟩
private theorem rep1_547 (hd : ¬ 4 ∣ 547) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_547 (hd : ¬ 4 ∣ 547) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_547 (hd : ¬ 4 ∣ 547) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_547 (hd : ¬ 4 ∣ 547) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_547 hd, rep2_547 hd, rep3_547 hd⟩
private theorem rep1_548 (hd : ¬ 4 ∣ 548) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_548 (hd : ¬ 4 ∣ 548) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_548 (hd : ¬ 4 ∣ 548) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_548 (hd : ¬ 4 ∣ 548) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_548 hd, rep2_548 hd, rep3_548 hd⟩
private theorem rep1_549 (hd : ¬ 4 ∣ 549) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_549 (hd : ¬ 4 ∣ 549) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_549 (hd : ¬ 4 ∣ 549) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 16, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_549 (hd : ¬ 4 ∣ 549) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_549 hd, rep2_549 hd, rep3_549 hd⟩
private theorem rep1_550 (hd : ¬ 4 ∣ 550) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_550 (hd : ¬ 4 ∣ 550) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_550 (hd : ¬ 4 ∣ 550) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_550 (hd : ¬ 4 ∣ 550) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_550 hd, rep2_550 hd, rep3_550 hd⟩
private theorem rep1_551 (hd : ¬ 4 ∣ 551) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_551 (hd : ¬ 4 ∣ 551) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 17, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_551 (hd : ¬ 4 ∣ 551) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 15, 15, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_551 (hd : ¬ 4 ∣ 551) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_551 hd, rep2_551 hd, rep3_551 hd⟩
private theorem rep1_552 (hd : ¬ 4 ∣ 552) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_552 (hd : ¬ 4 ∣ 552) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_552 (hd : ¬ 4 ∣ 552) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_552 (hd : ¬ 4 ∣ 552) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_552 hd, rep2_552 hd, rep3_552 hd⟩
private theorem rep1_553 (hd : ¬ 4 ∣ 553) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_553 (hd : ¬ 4 ∣ 553) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_553 (hd : ¬ 4 ∣ 553) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_553 (hd : ¬ 4 ∣ 553) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_553 hd, rep2_553 hd, rep3_553 hd⟩
private theorem rep1_554 (hd : ¬ 4 ∣ 554) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 18, 1, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_554 (hd : ¬ 4 ∣ 554) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 15, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_554 (hd : ¬ 4 ∣ 554) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 17, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_554 (hd : ¬ 4 ∣ 554) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_554 hd, rep2_554 hd, rep3_554 hd⟩
private theorem rep1_555 (hd : ¬ 4 ∣ 555) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_555 (hd : ¬ 4 ∣ 555) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 11, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_555 (hd : ¬ 4 ∣ 555) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 11, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_555 (hd : ¬ 4 ∣ 555) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_555 hd, rep2_555 hd, rep3_555 hd⟩
private theorem rep1_556 (hd : ¬ 4 ∣ 556) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_556 (hd : ¬ 4 ∣ 556) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_556 (hd : ¬ 4 ∣ 556) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_556 (hd : ¬ 4 ∣ 556) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_556 hd, rep2_556 hd, rep3_556 hd⟩
private theorem rep1_557 (hd : ¬ 4 ∣ 557) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 18, 2, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_557 (hd : ¬ 4 ∣ 557) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 8, 18, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_557 (hd : ¬ 4 ∣ 557) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 6, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_557 (hd : ¬ 4 ∣ 557) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_557 hd, rep2_557 hd, rep3_557 hd⟩
private theorem rep1_558 (hd : ¬ 4 ∣ 558) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 14, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_558 (hd : ¬ 4 ∣ 558) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 2, 4, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_558 (hd : ¬ 4 ∣ 558) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 14, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_558 (hd : ¬ 4 ∣ 558) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_558 hd, rep2_558 hd, rep3_558 hd⟩
private theorem rep1_559 (hd : ¬ 4 ∣ 559) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_559 (hd : ¬ 4 ∣ 559) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_559 (hd : ¬ 4 ∣ 559) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_559 (hd : ¬ 4 ∣ 559) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_559 hd, rep2_559 hd, rep3_559 hd⟩
private theorem rep1_560 (hd : ¬ 4 ∣ 560) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_560 (hd : ¬ 4 ∣ 560) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_560 (hd : ¬ 4 ∣ 560) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_560 (hd : ¬ 4 ∣ 560) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_560 hd, rep2_560 hd, rep3_560 hd⟩
private theorem rep1_561 (hd : ¬ 4 ∣ 561) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_561 (hd : ¬ 4 ∣ 561) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_561 (hd : ¬ 4 ∣ 561) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_561 (hd : ¬ 4 ∣ 561) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_561 hd, rep2_561 hd, rep3_561 hd⟩
private theorem rep1_562 (hd : ¬ 4 ∣ 562) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_562 (hd : ¬ 4 ∣ 562) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_562 (hd : ¬ 4 ∣ 562) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_562 (hd : ¬ 4 ∣ 562) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_562 hd, rep2_562 hd, rep3_562 hd⟩
private theorem rep1_563 (hd : ¬ 4 ∣ 563) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_563 (hd : ¬ 4 ∣ 563) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_563 (hd : ¬ 4 ∣ 563) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_563 (hd : ¬ 4 ∣ 563) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_563 hd, rep2_563 hd, rep3_563 hd⟩
private theorem rep1_564 (hd : ¬ 4 ∣ 564) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_564 (hd : ¬ 4 ∣ 564) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_564 (hd : ¬ 4 ∣ 564) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_564 (hd : ¬ 4 ∣ 564) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_564 hd, rep2_564 hd, rep3_564 hd⟩
private theorem rep1_565 (hd : ¬ 4 ∣ 565) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_565 (hd : ¬ 4 ∣ 565) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_565 (hd : ¬ 4 ∣ 565) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_565 (hd : ¬ 4 ∣ 565) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_565 hd, rep2_565 hd, rep3_565 hd⟩
private theorem rep1_566 (hd : ¬ 4 ∣ 566) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_566 (hd : ¬ 4 ∣ 566) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_566 (hd : ¬ 4 ∣ 566) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_566 (hd : ¬ 4 ∣ 566) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_566 hd, rep2_566 hd, rep3_566 hd⟩
private theorem rep1_567 (hd : ¬ 4 ∣ 567) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 14, 19, 1, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_567 (hd : ¬ 4 ∣ 567) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 13, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_567 (hd : ¬ 4 ∣ 567) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 11, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_567 (hd : ¬ 4 ∣ 567) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_567 hd, rep2_567 hd, rep3_567 hd⟩
private theorem rep1_568 (hd : ¬ 4 ∣ 568) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_568 (hd : ¬ 4 ∣ 568) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_568 (hd : ¬ 4 ∣ 568) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_568 (hd : ¬ 4 ∣ 568) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_568 hd, rep2_568 hd, rep3_568 hd⟩
private theorem rep1_569 (hd : ¬ 4 ∣ 569) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_569 (hd : ¬ 4 ∣ 569) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_569 (hd : ¬ 4 ∣ 569) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_569 (hd : ¬ 4 ∣ 569) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_569 hd, rep2_569 hd, rep3_569 hd⟩
private theorem rep1_570 (hd : ¬ 4 ∣ 570) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_570 (hd : ¬ 4 ∣ 570) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 11, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_570 (hd : ¬ 4 ∣ 570) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_570 (hd : ¬ 4 ∣ 570) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_570 hd, rep2_570 hd, rep3_570 hd⟩
private theorem rep1_571 (hd : ¬ 4 ∣ 571) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_571 (hd : ¬ 4 ∣ 571) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_571 (hd : ¬ 4 ∣ 571) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 15, 15, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_571 (hd : ¬ 4 ∣ 571) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_571 hd, rep2_571 hd, rep3_571 hd⟩
private theorem rep1_572 (hd : ¬ 4 ∣ 572) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_572 (hd : ¬ 4 ∣ 572) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_572 (hd : ¬ 4 ∣ 572) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_572 (hd : ¬ 4 ∣ 572) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_572 hd, rep2_572 hd, rep3_572 hd⟩
private theorem rep1_573 (hd : ¬ 4 ∣ 573) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_573 (hd : ¬ 4 ∣ 573) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_573 (hd : ¬ 4 ∣ 573) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_573 (hd : ¬ 4 ∣ 573) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_573 hd, rep2_573 hd, rep3_573 hd⟩
private theorem rep1_574 (hd : ¬ 4 ∣ 574) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_574 (hd : ¬ 4 ∣ 574) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_574 (hd : ¬ 4 ∣ 574) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 16, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_574 (hd : ¬ 4 ∣ 574) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_574 hd, rep2_574 hd, rep3_574 hd⟩
private theorem rep1_575 (hd : ¬ 4 ∣ 575) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_575 (hd : ¬ 4 ∣ 575) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 15, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_575 (hd : ¬ 4 ∣ 575) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 9, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_575 (hd : ¬ 4 ∣ 575) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_575 hd, rep2_575 hd, rep3_575 hd⟩
private theorem rep1_576 (hd : ¬ 4 ∣ 576) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_576 (hd : ¬ 4 ∣ 576) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_576 (hd : ¬ 4 ∣ 576) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_576 (hd : ¬ 4 ∣ 576) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_576 hd, rep2_576 hd, rep3_576 hd⟩
private theorem rep1_577 (hd : ¬ 4 ∣ 577) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_577 (hd : ¬ 4 ∣ 577) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_577 (hd : ¬ 4 ∣ 577) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_577 (hd : ¬ 4 ∣ 577) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_577 hd, rep2_577 hd, rep3_577 hd⟩
private theorem rep1_578 (hd : ¬ 4 ∣ 578) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_578 (hd : ¬ 4 ∣ 578) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_578 (hd : ¬ 4 ∣ 578) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_578 (hd : ¬ 4 ∣ 578) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_578 hd, rep2_578 hd, rep3_578 hd⟩
private theorem rep1_579 (hd : ¬ 4 ∣ 579) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_579 (hd : ¬ 4 ∣ 579) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_579 (hd : ¬ 4 ∣ 579) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 23, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_579 (hd : ¬ 4 ∣ 579) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_579 hd, rep2_579 hd, rep3_579 hd⟩
private theorem rep1_580 (hd : ¬ 4 ∣ 580) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_580 (hd : ¬ 4 ∣ 580) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_580 (hd : ¬ 4 ∣ 580) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_580 (hd : ¬ 4 ∣ 580) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_580 hd, rep2_580 hd, rep3_580 hd⟩
private theorem rep1_581 (hd : ¬ 4 ∣ 581) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_581 (hd : ¬ 4 ∣ 581) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_581 (hd : ¬ 4 ∣ 581) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_581 (hd : ¬ 4 ∣ 581) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_581 hd, rep2_581 hd, rep3_581 hd⟩
private theorem rep1_582 (hd : ¬ 4 ∣ 582) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_582 (hd : ¬ 4 ∣ 582) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_582 (hd : ¬ 4 ∣ 582) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_582 (hd : ¬ 4 ∣ 582) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_582 hd, rep2_582 hd, rep3_582 hd⟩
private theorem rep1_583 (hd : ¬ 4 ∣ 583) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_583 (hd : ¬ 4 ∣ 583) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_583 (hd : ¬ 4 ∣ 583) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 7, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_583 (hd : ¬ 4 ∣ 583) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_583 hd, rep2_583 hd, rep3_583 hd⟩
private theorem rep1_584 (hd : ¬ 4 ∣ 584) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_584 (hd : ¬ 4 ∣ 584) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_584 (hd : ¬ 4 ∣ 584) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_584 (hd : ¬ 4 ∣ 584) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_584 hd, rep2_584 hd, rep3_584 hd⟩
private theorem rep1_585 (hd : ¬ 4 ∣ 585) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_585 (hd : ¬ 4 ∣ 585) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 22, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_585 (hd : ¬ 4 ∣ 585) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_585 (hd : ¬ 4 ∣ 585) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_585 hd, rep2_585 hd, rep3_585 hd⟩
private theorem rep1_586 (hd : ¬ 4 ∣ 586) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 17, 12, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_586 (hd : ¬ 4 ∣ 586) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_586 (hd : ¬ 4 ∣ 586) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 10, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_586 (hd : ¬ 4 ∣ 586) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_586 hd, rep2_586 hd, rep3_586 hd⟩
private theorem rep1_587 (hd : ¬ 4 ∣ 587) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_587 (hd : ¬ 4 ∣ 587) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_587 (hd : ¬ 4 ∣ 587) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 17, 17, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_587 (hd : ¬ 4 ∣ 587) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_587 hd, rep2_587 hd, rep3_587 hd⟩
private theorem rep1_588 (hd : ¬ 4 ∣ 588) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_588 (hd : ¬ 4 ∣ 588) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_588 (hd : ¬ 4 ∣ 588) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_588 (hd : ¬ 4 ∣ 588) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_588 hd, rep2_588 hd, rep3_588 hd⟩
private theorem rep1_589 (hd : ¬ 4 ∣ 589) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_589 (hd : ¬ 4 ∣ 589) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_589 (hd : ¬ 4 ∣ 589) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 14, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_589 (hd : ¬ 4 ∣ 589) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_589 hd, rep2_589 hd, rep3_589 hd⟩
private theorem rep1_590 (hd : ¬ 4 ∣ 590) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_590 (hd : ¬ 4 ∣ 590) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 18, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_590 (hd : ¬ 4 ∣ 590) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 18, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_590 (hd : ¬ 4 ∣ 590) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_590 hd, rep2_590 hd, rep3_590 hd⟩
private theorem rep1_591 (hd : ¬ 4 ∣ 591) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 23, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_591 (hd : ¬ 4 ∣ 591) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_591 (hd : ¬ 4 ∣ 591) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_591 (hd : ¬ 4 ∣ 591) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_591 hd, rep2_591 hd, rep3_591 hd⟩
private theorem rep1_592 (hd : ¬ 4 ∣ 592) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_592 (hd : ¬ 4 ∣ 592) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_592 (hd : ¬ 4 ∣ 592) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_592 (hd : ¬ 4 ∣ 592) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_592 hd, rep2_592 hd, rep3_592 hd⟩
private theorem rep1_593 (hd : ¬ 4 ∣ 593) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_593 (hd : ¬ 4 ∣ 593) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_593 (hd : ¬ 4 ∣ 593) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 16, 16, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_593 (hd : ¬ 4 ∣ 593) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_593 hd, rep2_593 hd, rep3_593 hd⟩
private theorem rep1_594 (hd : ¬ 4 ∣ 594) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_594 (hd : ¬ 4 ∣ 594) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_594 (hd : ¬ 4 ∣ 594) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_594 (hd : ¬ 4 ∣ 594) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_594 hd, rep2_594 hd, rep3_594 hd⟩
private theorem rep1_595 (hd : ¬ 4 ∣ 595) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 16, 17, 7, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_595 (hd : ¬ 4 ∣ 595) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 3, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_595 (hd : ¬ 4 ∣ 595) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 3, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_595 (hd : ¬ 4 ∣ 595) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_595 hd, rep2_595 hd, rep3_595 hd⟩
private theorem rep1_596 (hd : ¬ 4 ∣ 596) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_596 (hd : ¬ 4 ∣ 596) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_596 (hd : ¬ 4 ∣ 596) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_596 (hd : ¬ 4 ∣ 596) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_596 hd, rep2_596 hd, rep3_596 hd⟩
private theorem rep1_597 (hd : ¬ 4 ∣ 597) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_597 (hd : ¬ 4 ∣ 597) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_597 (hd : ¬ 4 ∣ 597) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 24, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_597 (hd : ¬ 4 ∣ 597) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_597 hd, rep2_597 hd, rep3_597 hd⟩
private theorem rep1_598 (hd : ¬ 4 ∣ 598) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 8, 22, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_598 (hd : ¬ 4 ∣ 598) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 24, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_598 (hd : ¬ 4 ∣ 598) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 12, 18, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_598 (hd : ¬ 4 ∣ 598) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_598 hd, rep2_598 hd, rep3_598 hd⟩
private theorem rep1_599 (hd : ¬ 4 ∣ 599) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 19, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_599 (hd : ¬ 4 ∣ 599) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 19, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_599 (hd : ¬ 4 ∣ 599) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 15, 17, 9, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_599 (hd : ¬ 4 ∣ 599) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_599 hd, rep2_599 hd, rep3_599 hd⟩
private theorem rep1_600 (hd : ¬ 4 ∣ 600) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_600 (hd : ¬ 4 ∣ 600) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_600 (hd : ¬ 4 ∣ 600) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_600 (hd : ¬ 4 ∣ 600) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_600 hd, rep2_600 hd, rep3_600 hd⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  exact block_576_600 n h576 hN h0

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

def H2 : Prop := ∀ n : ℕ, 600 < n → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a284343_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a284343_R1_H2_R1_H2_R1_H2_R1
