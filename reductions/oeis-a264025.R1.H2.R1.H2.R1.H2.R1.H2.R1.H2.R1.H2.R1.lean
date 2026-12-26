import OMAReductions.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a264025.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2750 (cases in [2601, 2750]). -/

namespace OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2601 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2601 ∧ u % 4 = 1 ∧ 8 * (2601 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 37, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2602 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2602 ∧ u % 4 = 1 ∧ 8 * (2602 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 103, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2603 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2603 ∧ u % 4 = 1 ∧ 8 * (2603 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨10, 69, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2604 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2604 ∧ u % 4 = 1 ∧ 8 * (2604 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 105, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2605 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2605 ∧ u % 4 = 1 ∧ 8 * (2605 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 45, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2606 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2606 ∧ u % 4 = 1 ∧ 8 * (2606 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 141, 31, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2607 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2607 ∧ u % 4 = 1 ∧ 8 * (2607 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 101, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2608 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2608 ∧ u % 4 = 1 ∧ 8 * (2608 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 97, 107, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2609 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2609 ∧ u % 4 = 1 ∧ 8 * (2609 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2610 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2610 ∧ u % 4 = 1 ∧ 8 * (2610 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 97, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2611 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2611 ∧ u % 4 = 1 ∧ 8 * (2611 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2612 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2612 ∧ u % 4 = 1 ∧ 8 * (2612 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2613 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2613 ∧ u % 4 = 1 ∧ 8 * (2613 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2614 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2614 ∧ u % 4 = 1 ∧ 8 * (2614 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 109, 95, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2615 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2615 ∧ u % 4 = 1 ∧ 8 * (2615 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2616 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2616 ∧ u % 4 = 1 ∧ 8 * (2616 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 109, 95, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2617 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2617 ∧ u % 4 = 1 ∧ 8 * (2617 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 85, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2618 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2618 ∧ u % 4 = 1 ∧ 8 * (2618 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2619 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2619 ∧ u % 4 = 1 ∧ 8 * (2619 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 109, 95, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2620 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2620 ∧ u % 4 = 1 ∧ 8 * (2620 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2621 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2621 ∧ u % 4 = 1 ∧ 8 * (2621 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 21, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2622 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2622 ∧ u % 4 = 1 ∧ 8 * (2622 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2623 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2623 ∧ u % 4 = 1 ∧ 8 * (2623 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 47, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2624 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2624 ∧ u % 4 = 1 ∧ 8 * (2624 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2625 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2625 ∧ u % 4 = 1 ∧ 8 * (2625 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 137, 47, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2626 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2626 ∧ u % 4 = 1 ∧ 8 * (2626 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2627 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2627 ∧ u % 4 = 1 ∧ 8 * (2627 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 33, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2628 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2628 ∧ u % 4 = 1 ∧ 8 * (2628 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2629 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2629 ∧ u % 4 = 1 ∧ 8 * (2629 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2630 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2630 ∧ u % 4 = 1 ∧ 8 * (2630 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2631 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2631 ∧ u % 4 = 1 ∧ 8 * (2631 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2632 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2632 ∧ u % 4 = 1 ∧ 8 * (2632 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2633 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2633 ∧ u % 4 = 1 ∧ 8 * (2633 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2634 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2634 ∧ u % 4 = 1 ∧ 8 * (2634 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2635 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2635 ∧ u % 4 = 1 ∧ 8 * (2635 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2636 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2636 ∧ u % 4 = 1 ∧ 8 * (2636 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 33, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2637 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2637 ∧ u % 4 = 1 ∧ 8 * (2637 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2638 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2638 ∧ u % 4 = 1 ∧ 8 * (2638 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 77, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2639 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2639 ∧ u % 4 = 1 ∧ 8 * (2639 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2640 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2640 ∧ u % 4 = 1 ∧ 8 * (2640 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 25, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2641 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2641 ∧ u % 4 = 1 ∧ 8 * (2641 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 9, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2642 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2642 ∧ u % 4 = 1 ∧ 8 * (2642 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2643 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2643 ∧ u % 4 = 1 ∧ 8 * (2643 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 1, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2644 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2644 ∧ u % 4 = 1 ∧ 8 * (2644 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2645 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2645 ∧ u % 4 = 1 ∧ 8 * (2645 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 57, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2646 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2646 ∧ u % 4 = 1 ∧ 8 * (2646 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 89, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2647 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2647 ∧ u % 4 = 1 ∧ 8 * (2647 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2648 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2648 ∧ u % 4 = 1 ∧ 8 * (2648 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 9, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2649 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2649 ∧ u % 4 = 1 ∧ 8 * (2649 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2650 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2650 ∧ u % 4 = 1 ∧ 8 * (2650 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2651 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2651 ∧ u % 4 = 1 ∧ 8 * (2651 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2652 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2652 ∧ u % 4 = 1 ∧ 8 * (2652 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2653 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2653 ∧ u % 4 = 1 ∧ 8 * (2653 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 81, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2654 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2654 ∧ u % 4 = 1 ∧ 8 * (2654 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2655 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2655 ∧ u % 4 = 1 ∧ 8 * (2655 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 13, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2656 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2656 ∧ u % 4 = 1 ∧ 8 * (2656 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 101, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2657 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2657 ∧ u % 4 = 1 ∧ 8 * (2657 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2658 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2658 ∧ u % 4 = 1 ∧ 8 * (2658 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 87, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2659 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2659 ∧ u % 4 = 1 ∧ 8 * (2659 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2660 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2660 ∧ u % 4 = 1 ∧ 8 * (2660 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 117, 87, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2661 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2661 ∧ u % 4 = 1 ∧ 8 * (2661 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 49, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2662 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2662 ∧ u % 4 = 1 ∧ 8 * (2662 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2663 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2663 ∧ u % 4 = 1 ∧ 8 * (2663 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 117, 87, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2664 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2664 ∧ u % 4 = 1 ∧ 8 * (2664 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2665 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2665 ∧ u % 4 = 1 ∧ 8 * (2665 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2666 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2666 ∧ u % 4 = 1 ∧ 8 * (2666 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 37, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2667 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2667 ∧ u % 4 = 1 ∧ 8 * (2667 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2668 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2668 ∧ u % 4 = 1 ∧ 8 * (2668 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 101, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2669 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2669 ∧ u % 4 = 1 ∧ 8 * (2669 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2670 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2670 ∧ u % 4 = 1 ∧ 8 * (2670 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 17, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2671 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2671 ∧ u % 4 = 1 ∧ 8 * (2671 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 45, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2672 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2672 ∧ u % 4 = 1 ∧ 8 * (2672 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 51, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2673 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2673 ∧ u % 4 = 1 ∧ 8 * (2673 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨11, 97, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2674 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2674 ∧ u % 4 = 1 ∧ 8 * (2674 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2675 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2675 ∧ u % 4 = 1 ∧ 8 * (2675 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨19, 1, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2676 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2676 ∧ u % 4 = 1 ∧ 8 * (2676 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 69, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2677 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2677 ∧ u % 4 = 1 ∧ 8 * (2677 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2678 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2678 ∧ u % 4 = 1 ∧ 8 * (2678 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2679 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2679 ∧ u % 4 = 1 ∧ 8 * (2679 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2680 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2680 ∧ u % 4 = 1 ∧ 8 * (2680 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 93, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2681 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2681 ∧ u % 4 = 1 ∧ 8 * (2681 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 69, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2682 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2682 ∧ u % 4 = 1 ∧ 8 * (2682 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 61, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2683 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2683 ∧ u % 4 = 1 ∧ 8 * (2683 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2684 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2684 ∧ u % 4 = 1 ∧ 8 * (2684 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2685 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2685 ∧ u % 4 = 1 ∧ 8 * (2685 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2686 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2686 ∧ u % 4 = 1 ∧ 8 * (2686 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2687 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2687 ∧ u % 4 = 1 ∧ 8 * (2687 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 57, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2688 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2688 ∧ u % 4 = 1 ∧ 8 * (2688 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 73, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2689 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2689 ∧ u % 4 = 1 ∧ 8 * (2689 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 21, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2690 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2690 ∧ u % 4 = 1 ∧ 8 * (2690 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 57, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2691 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2691 ∧ u % 4 = 1 ∧ 8 * (2691 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 61, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2692 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2692 ∧ u % 4 = 1 ∧ 8 * (2692 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 83, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2693 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2693 ∧ u % 4 = 1 ∧ 8 * (2693 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2694 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2694 ∧ u % 4 = 1 ∧ 8 * (2694 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 83, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2695 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2695 ∧ u % 4 = 1 ∧ 8 * (2695 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2696 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2696 ∧ u % 4 = 1 ∧ 8 * (2696 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2697 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2697 ∧ u % 4 = 1 ∧ 8 * (2697 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2698 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2698 ∧ u % 4 = 1 ∧ 8 * (2698 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2699 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2699 ∧ u % 4 = 1 ∧ 8 * (2699 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 57, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2700 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2700 ∧ u % 4 = 1 ∧ 8 * (2700 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 53, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2701 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2701 ∧ u % 4 = 1 ∧ 8 * (2701 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 41, 141, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2702 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2702 ∧ u % 4 = 1 ∧ 8 * (2702 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 147, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2703 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2703 ∧ u % 4 = 1 ∧ 8 * (2703 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 53, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2704 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2704 ∧ u % 4 = 1 ∧ 8 * (2704 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 147, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2705 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2705 ∧ u % 4 = 1 ∧ 8 * (2705 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 147, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2706 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2706 ∧ u % 4 = 1 ∧ 8 * (2706 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 121, 83, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2707 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2707 ∧ u % 4 = 1 ∧ 8 * (2707 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2708 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2708 ∧ u % 4 = 1 ∧ 8 * (2708 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2709 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2709 ∧ u % 4 = 1 ∧ 8 * (2709 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2710 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2710 ∧ u % 4 = 1 ∧ 8 * (2710 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 63, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2711 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2711 ∧ u % 4 = 1 ∧ 8 * (2711 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 109, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2712 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2712 ∧ u % 4 = 1 ∧ 8 * (2712 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 147, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2713 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2713 ∧ u % 4 = 1 ∧ 8 * (2713 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 109, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2714 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2714 ∧ u % 4 = 1 ∧ 8 * (2714 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 9, 147, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2715 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2715 ∧ u % 4 = 1 ∧ 8 * (2715 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 77, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2716 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2716 ∧ u % 4 = 1 ∧ 8 * (2716 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2717 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2717 ∧ u % 4 = 1 ∧ 8 * (2717 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 97, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2718 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2718 ∧ u % 4 = 1 ∧ 8 * (2718 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2719 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2719 ∧ u % 4 = 1 ∧ 8 * (2719 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 97, 111, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2720 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2720 ∧ u % 4 = 1 ∧ 8 * (2720 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 145, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2721 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2721 ∧ u % 4 = 1 ∧ 8 * (2721 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 49, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2722 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2722 ∧ u % 4 = 1 ∧ 8 * (2722 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 145, 27, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2723 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2723 ∧ u % 4 = 1 ∧ 8 * (2723 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 147, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2724 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2724 ∧ u % 4 = 1 ∧ 8 * (2724 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨12, 49, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2725 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2725 ∧ u % 4 = 1 ∧ 8 * (2725 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 113, 95, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2726 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2726 ∧ u % 4 = 1 ∧ 8 * (2726 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 97, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2727 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2727 ∧ u % 4 = 1 ∧ 8 * (2727 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 113, 95, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2728 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2728 ∧ u % 4 = 1 ∧ 8 * (2728 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 143, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2729 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2729 ∧ u % 4 = 1 ∧ 8 * (2729 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 145, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2730 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2730 ∧ u % 4 = 1 ∧ 8 * (2730 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2731 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2731 ∧ u % 4 = 1 ∧ 8 * (2731 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 97, 111, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2732 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2732 ∧ u % 4 = 1 ∧ 8 * (2732 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 13, 147, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2733 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2733 ∧ u % 4 = 1 ∧ 8 * (2733 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 37, 143, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2734 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2734 ∧ u % 4 = 1 ∧ 8 * (2734 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 145, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2735 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2735 ∧ u % 4 = 1 ∧ 8 * (2735 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2736 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2736 ∧ u % 4 = 1 ∧ 8 * (2736 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 145, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2737 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2737 ∧ u % 4 = 1 ∧ 8 * (2737 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 93, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2738 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2738 ∧ u % 4 = 1 ∧ 8 * (2738 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 147, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2739 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2739 ∧ u % 4 = 1 ∧ 8 * (2739 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2740 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2740 ∧ u % 4 = 1 ∧ 8 * (2740 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2741 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2741 ∧ u % 4 = 1 ∧ 8 * (2741 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 69, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2742 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2742 ∧ u % 4 = 1 ∧ 8 * (2742 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 65, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2743 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2743 ∧ u % 4 = 1 ∧ 8 * (2743 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 69, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2744 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2744 ∧ u % 4 = 1 ∧ 8 * (2744 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2745 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2745 ∧ u % 4 = 1 ∧ 8 * (2745 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 65, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2746 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2746 ∧ u % 4 = 1 ∧ 8 * (2746 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2747 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2747 ∧ u % 4 = 1 ∧ 8 * (2747 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2748 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2748 ∧ u % 4 = 1 ∧ 8 * (2748 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 45, 141, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2749 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2749 ∧ u % 4 = 1 ∧ 8 * (2749 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 145, 31, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2750 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2750 ∧ u % 4 = 1 ∧ 8 * (2750 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 69, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2601_2625 (n : ℕ) (hlo : 2601 ≤ n) (hhi : n ≤ 2625) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2601
  · exact exists_2602
  · exact exists_2603
  · exact exists_2604
  · exact exists_2605
  · exact exists_2606
  · exact exists_2607
  · exact exists_2608
  · exact exists_2609
  · exact exists_2610
  · exact exists_2611
  · exact exists_2612
  · exact exists_2613
  · exact exists_2614
  · exact exists_2615
  · exact exists_2616
  · exact exists_2617
  · exact exists_2618
  · exact exists_2619
  · exact exists_2620
  · exact exists_2621
  · exact exists_2622
  · exact exists_2623
  · exact exists_2624
  · exact exists_2625
private theorem block_2626_2650 (n : ℕ) (hlo : 2626 ≤ n) (hhi : n ≤ 2650) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2626
  · exact exists_2627
  · exact exists_2628
  · exact exists_2629
  · exact exists_2630
  · exact exists_2631
  · exact exists_2632
  · exact exists_2633
  · exact exists_2634
  · exact exists_2635
  · exact exists_2636
  · exact exists_2637
  · exact exists_2638
  · exact exists_2639
  · exact exists_2640
  · exact exists_2641
  · exact exists_2642
  · exact exists_2643
  · exact exists_2644
  · exact exists_2645
  · exact exists_2646
  · exact exists_2647
  · exact exists_2648
  · exact exists_2649
  · exact exists_2650
private theorem block_2651_2675 (n : ℕ) (hlo : 2651 ≤ n) (hhi : n ≤ 2675) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2651
  · exact exists_2652
  · exact exists_2653
  · exact exists_2654
  · exact exists_2655
  · exact exists_2656
  · exact exists_2657
  · exact exists_2658
  · exact exists_2659
  · exact exists_2660
  · exact exists_2661
  · exact exists_2662
  · exact exists_2663
  · exact exists_2664
  · exact exists_2665
  · exact exists_2666
  · exact exists_2667
  · exact exists_2668
  · exact exists_2669
  · exact exists_2670
  · exact exists_2671
  · exact exists_2672
  · exact exists_2673
  · exact exists_2674
  · exact exists_2675
private theorem block_2676_2700 (n : ℕ) (hlo : 2676 ≤ n) (hhi : n ≤ 2700) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2676
  · exact exists_2677
  · exact exists_2678
  · exact exists_2679
  · exact exists_2680
  · exact exists_2681
  · exact exists_2682
  · exact exists_2683
  · exact exists_2684
  · exact exists_2685
  · exact exists_2686
  · exact exists_2687
  · exact exists_2688
  · exact exists_2689
  · exact exists_2690
  · exact exists_2691
  · exact exists_2692
  · exact exists_2693
  · exact exists_2694
  · exact exists_2695
  · exact exists_2696
  · exact exists_2697
  · exact exists_2698
  · exact exists_2699
  · exact exists_2700
private theorem block_2701_2725 (n : ℕ) (hlo : 2701 ≤ n) (hhi : n ≤ 2725) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2701
  · exact exists_2702
  · exact exists_2703
  · exact exists_2704
  · exact exists_2705
  · exact exists_2706
  · exact exists_2707
  · exact exists_2708
  · exact exists_2709
  · exact exists_2710
  · exact exists_2711
  · exact exists_2712
  · exact exists_2713
  · exact exists_2714
  · exact exists_2715
  · exact exists_2716
  · exact exists_2717
  · exact exists_2718
  · exact exists_2719
  · exact exists_2720
  · exact exists_2721
  · exact exists_2722
  · exact exists_2723
  · exact exists_2724
  · exact exists_2725
private theorem block_2726_2750 (n : ℕ) (hlo : 2726 ≤ n) (hhi : n ≤ 2750) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2726
  · exact exists_2727
  · exact exists_2728
  · exact exists_2729
  · exact exists_2730
  · exact exists_2731
  · exact exists_2732
  · exact exists_2733
  · exact exists_2734
  · exact exists_2735
  · exact exists_2736
  · exact exists_2737
  · exact exists_2738
  · exact exists_2739
  · exact exists_2740
  · exact exists_2741
  · exact exists_2742
  · exact exists_2743
  · exact exists_2744
  · exact exists_2745
  · exact exists_2746
  · exact exists_2747
  · exact exists_2748
  · exact exists_2749
  · exact exists_2750

private theorem of_range (n : ℕ) (hlo : 2601 ≤ n) (hN : n ≤ 2750) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  rcases Nat.lt_or_ge n 2626 with h2626 | h2626
  · exact block_2601_2625 n hlo (Nat.lt_succ_iff.mp h2626)
  rcases Nat.lt_or_ge n 2651 with h2651 | h2651
  · exact block_2626_2650 n h2626 (Nat.lt_succ_iff.mp h2651)
  rcases Nat.lt_or_ge n 2676 with h2676 | h2676
  · exact block_2651_2675 n h2651 (Nat.lt_succ_iff.mp h2676)
  rcases Nat.lt_or_ge n 2701 with h2701 | h2701
  · exact block_2676_2700 n h2676 (Nat.lt_succ_iff.mp h2701)
  rcases Nat.lt_or_ge n 2726 with h2726 | h2726
  · exact block_2701_2725 n h2701 (Nat.lt_succ_iff.mp h2726)
  exact block_2726_2750 n h2726 hN

def H1 : Prop := ∀ n : ℕ, 2600 < n → n ≤ 2750 → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

def H2 : Prop := ∀ n : ℕ, 2750 < n → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
