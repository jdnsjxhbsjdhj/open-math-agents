import OMAReductions.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154723.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2751 (cases in [2602, 2751]). -/

namespace OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154723

private theorem exists_2602 (h3 : 2602 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2602 ∧ 2602 < b ∧ a + b = 2 * 2602 :=
  ⟨2557, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2603 (h3 : 2603 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2603 ∧ 2603 < b ∧ a + b = 2 * 2603 :=
  absurd (by decide) h3
private theorem exists_2604 (h3 : 2604 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2604 ∧ 2604 < b ∧ a + b = 2 * 2604 :=
  ⟨2591, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2605 (h3 : 2605 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2605 ∧ 2605 < b ∧ a + b = 2 * 2605 :=
  ⟨2593, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2606 (h3 : 2606 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2606 ∧ 2606 < b ∧ a + b = 2 * 2606 :=
  absurd (by decide) h3
private theorem exists_2607 (h3 : 2607 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2607 ∧ 2607 < b ∧ a + b = 2 * 2607 :=
  ⟨2593, 2621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2608 (h3 : 2608 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2608 ∧ 2608 < b ∧ a + b = 2 * 2608 :=
  ⟨2557, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2609 (h3 : 2609 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2609 ∧ 2609 < b ∧ a + b = 2 * 2609 :=
  absurd (by decide) h3
private theorem exists_2610 (h3 : 2610 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2610 ∧ 2610 < b ∧ a + b = 2 * 2610 :=
  ⟨2557, 2663, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2611 (h3 : 2611 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2611 ∧ 2611 < b ∧ a + b = 2 * 2611 :=
  ⟨2551, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2612 (h3 : 2612 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2612 ∧ 2612 < b ∧ a + b = 2 * 2612 :=
  absurd (by decide) h3
private theorem exists_2613 (h3 : 2613 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2613 ∧ 2613 < b ∧ a + b = 2 * 2613 :=
  ⟨2609, 2617, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2614 (h3 : 2614 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2614 ∧ 2614 < b ∧ a + b = 2 * 2614 :=
  ⟨2557, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2615 (h3 : 2615 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2615 ∧ 2615 < b ∧ a + b = 2 * 2615 :=
  absurd (by decide) h3
private theorem exists_2616 (h3 : 2616 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2616 ∧ 2616 < b ∧ a + b = 2 * 2616 :=
  ⟨2549, 2683, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2617 (h3 : 2617 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2617 ∧ 2617 < b ∧ a + b = 2 * 2617 :=
  ⟨2557, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2618 (h3 : 2618 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2618 ∧ 2618 < b ∧ a + b = 2 * 2618 :=
  absurd (by decide) h3
private theorem exists_2619 (h3 : 2619 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2619 ∧ 2619 < b ∧ a + b = 2 * 2619 :=
  ⟨2617, 2621, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2620 (h3 : 2620 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2620 ∧ 2620 < b ∧ a + b = 2 * 2620 :=
  ⟨2593, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2621 (h3 : 2621 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2621 ∧ 2621 < b ∧ a + b = 2 * 2621 :=
  absurd (by decide) h3
private theorem exists_2622 (h3 : 2622 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2622 ∧ 2622 < b ∧ a + b = 2 * 2622 :=
  ⟨2557, 2687, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2623 (h3 : 2623 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2623 ∧ 2623 < b ∧ a + b = 2 * 2623 :=
  ⟨2557, 2689, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2624 (h3 : 2624 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2624 ∧ 2624 < b ∧ a + b = 2 * 2624 :=
  absurd (by decide) h3
private theorem exists_2625 (h3 : 2625 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2625 ∧ 2625 < b ∧ a + b = 2 * 2625 :=
  ⟨2617, 2633, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2626 (h3 : 2626 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2626 ∧ 2626 < b ∧ a + b = 2 * 2626 :=
  ⟨2593, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2627 (h3 : 2627 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2627 ∧ 2627 < b ∧ a + b = 2 * 2627 :=
  absurd (by decide) h3
private theorem exists_2628 (h3 : 2628 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2628 ∧ 2628 < b ∧ a + b = 2 * 2628 :=
  ⟨2609, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2629 (h3 : 2629 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2629 ∧ 2629 < b ∧ a + b = 2 * 2629 :=
  ⟨2551, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2630 (h3 : 2630 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2630 ∧ 2630 < b ∧ a + b = 2 * 2630 :=
  absurd (by decide) h3
private theorem exists_2631 (h3 : 2631 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2631 ∧ 2631 < b ∧ a + b = 2 * 2631 :=
  ⟨2591, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2632 (h3 : 2632 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2632 ∧ 2632 < b ∧ a + b = 2 * 2632 :=
  ⟨2617, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2633 (h3 : 2633 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2633 ∧ 2633 < b ∧ a + b = 2 * 2633 :=
  absurd (by decide) h3
private theorem exists_2634 (h3 : 2634 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2634 ∧ 2634 < b ∧ a + b = 2 * 2634 :=
  ⟨2621, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2635 (h3 : 2635 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2635 ∧ 2635 < b ∧ a + b = 2 * 2635 :=
  ⟨2593, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2636 (h3 : 2636 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2636 ∧ 2636 < b ∧ a + b = 2 * 2636 :=
  absurd (by decide) h3
private theorem exists_2637 (h3 : 2637 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2637 ∧ 2637 < b ∧ a + b = 2 * 2637 :=
  ⟨2617, 2657, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2638 (h3 : 2638 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2638 ∧ 2638 < b ∧ a + b = 2 * 2638 :=
  ⟨2617, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2639 (h3 : 2639 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2639 ∧ 2639 < b ∧ a + b = 2 * 2639 :=
  absurd (by decide) h3
private theorem exists_2640 (h3 : 2640 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2640 ∧ 2640 < b ∧ a + b = 2 * 2640 :=
  ⟨2633, 2647, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2641 (h3 : 2641 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2641 ∧ 2641 < b ∧ a + b = 2 * 2641 :=
  ⟨2593, 2689, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2642 (h3 : 2642 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2642 ∧ 2642 < b ∧ a + b = 2 * 2642 :=
  absurd (by decide) h3
private theorem exists_2643 (h3 : 2643 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2643 ∧ 2643 < b ∧ a + b = 2 * 2643 :=
  ⟨2609, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2644 (h3 : 2644 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2644 ∧ 2644 < b ∧ a + b = 2 * 2644 :=
  ⟨2617, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2645 (h3 : 2645 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2645 ∧ 2645 < b ∧ a + b = 2 * 2645 :=
  absurd (by decide) h3
private theorem exists_2646 (h3 : 2646 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2646 ∧ 2646 < b ∧ a + b = 2 * 2646 :=
  ⟨2633, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2647 (h3 : 2647 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2647 ∧ 2647 < b ∧ a + b = 2 * 2647 :=
  ⟨2617, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2648 (h3 : 2648 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2648 ∧ 2648 < b ∧ a + b = 2 * 2648 :=
  absurd (by decide) h3
private theorem exists_2649 (h3 : 2649 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2649 ∧ 2649 < b ∧ a + b = 2 * 2649 :=
  ⟨2621, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2650 (h3 : 2650 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2650 ∧ 2650 < b ∧ a + b = 2 * 2650 :=
  ⟨2617, 2683, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2651 (h3 : 2651 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2651 ∧ 2651 < b ∧ a + b = 2 * 2651 :=
  absurd (by decide) h3
private theorem exists_2652 (h3 : 2652 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2652 ∧ 2652 < b ∧ a + b = 2 * 2652 :=
  ⟨2647, 2657, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2653 (h3 : 2653 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2653 ∧ 2653 < b ∧ a + b = 2 * 2653 :=
  ⟨2647, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2654 (h3 : 2654 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2654 ∧ 2654 < b ∧ a + b = 2 * 2654 :=
  absurd (by decide) h3
private theorem exists_2655 (h3 : 2655 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2655 ∧ 2655 < b ∧ a + b = 2 * 2655 :=
  ⟨2647, 2663, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2656 (h3 : 2656 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2656 ∧ 2656 < b ∧ a + b = 2 * 2656 :=
  ⟨2593, 2719, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2657 (h3 : 2657 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2657 ∧ 2657 < b ∧ a + b = 2 * 2657 :=
  absurd (by decide) h3
private theorem exists_2658 (h3 : 2658 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2658 ∧ 2658 < b ∧ a + b = 2 * 2658 :=
  ⟨2657, 2659, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2659 (h3 : 2659 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2659 ∧ 2659 < b ∧ a + b = 2 * 2659 :=
  ⟨2647, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2660 (h3 : 2660 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2660 ∧ 2660 < b ∧ a + b = 2 * 2660 :=
  absurd (by decide) h3
private theorem exists_2661 (h3 : 2661 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2661 ∧ 2661 < b ∧ a + b = 2 * 2661 :=
  ⟨2659, 2663, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2662 (h3 : 2662 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2662 ∧ 2662 < b ∧ a + b = 2 * 2662 :=
  ⟨2647, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2663 (h3 : 2663 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2663 ∧ 2663 < b ∧ a + b = 2 * 2663 :=
  absurd (by decide) h3
private theorem exists_2664 (h3 : 2664 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2664 ∧ 2664 < b ∧ a + b = 2 * 2664 :=
  ⟨2657, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2665 (h3 : 2665 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2665 ∧ 2665 < b ∧ a + b = 2 * 2665 :=
  ⟨2659, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2666 (h3 : 2666 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2666 ∧ 2666 < b ∧ a + b = 2 * 2666 :=
  absurd (by decide) h3
private theorem exists_2667 (h3 : 2667 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2667 ∧ 2667 < b ∧ a + b = 2 * 2667 :=
  ⟨2663, 2671, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2668 (h3 : 2668 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2668 ∧ 2668 < b ∧ a + b = 2 * 2668 :=
  ⟨2659, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2669 (h3 : 2669 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2669 ∧ 2669 < b ∧ a + b = 2 * 2669 :=
  absurd (by decide) h3
private theorem exists_2670 (h3 : 2670 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2670 ∧ 2670 < b ∧ a + b = 2 * 2670 :=
  ⟨2663, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2671 (h3 : 2671 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2671 ∧ 2671 < b ∧ a + b = 2 * 2671 :=
  ⟨2659, 2683, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2672 (h3 : 2672 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2672 ∧ 2672 < b ∧ a + b = 2 * 2672 :=
  absurd (by decide) h3
private theorem exists_2673 (h3 : 2673 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2673 ∧ 2673 < b ∧ a + b = 2 * 2673 :=
  ⟨2663, 2683, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2674 (h3 : 2674 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2674 ∧ 2674 < b ∧ a + b = 2 * 2674 :=
  ⟨2671, 2677, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2675 (h3 : 2675 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2675 ∧ 2675 < b ∧ a + b = 2 * 2675 :=
  absurd (by decide) h3
private theorem exists_2676 (h3 : 2676 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2676 ∧ 2676 < b ∧ a + b = 2 * 2676 :=
  ⟨2663, 2689, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2677 (h3 : 2677 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2677 ∧ 2677 < b ∧ a + b = 2 * 2677 :=
  ⟨2671, 2683, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2678 (h3 : 2678 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2678 ∧ 2678 < b ∧ a + b = 2 * 2678 :=
  absurd (by decide) h3
private theorem exists_2679 (h3 : 2679 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2679 ∧ 2679 < b ∧ a + b = 2 * 2679 :=
  ⟨2671, 2687, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2680 (h3 : 2680 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2680 ∧ 2680 < b ∧ a + b = 2 * 2680 :=
  ⟨2677, 2683, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2681 (h3 : 2681 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2681 ∧ 2681 < b ∧ a + b = 2 * 2681 :=
  absurd (by decide) h3
private theorem exists_2682 (h3 : 2682 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2682 ∧ 2682 < b ∧ a + b = 2 * 2682 :=
  ⟨2677, 2687, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2683 (h3 : 2683 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2683 ∧ 2683 < b ∧ a + b = 2 * 2683 :=
  ⟨2677, 2689, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2684 (h3 : 2684 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2684 ∧ 2684 < b ∧ a + b = 2 * 2684 :=
  absurd (by decide) h3
private theorem exists_2685 (h3 : 2685 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2685 ∧ 2685 < b ∧ a + b = 2 * 2685 :=
  ⟨2683, 2687, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2686 (h3 : 2686 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2686 ∧ 2686 < b ∧ a + b = 2 * 2686 :=
  ⟨2683, 2689, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2687 (h3 : 2687 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2687 ∧ 2687 < b ∧ a + b = 2 * 2687 :=
  absurd (by decide) h3
private theorem exists_2688 (h3 : 2688 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2688 ∧ 2688 < b ∧ a + b = 2 * 2688 :=
  ⟨2687, 2689, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2689 (h3 : 2689 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2689 ∧ 2689 < b ∧ a + b = 2 * 2689 :=
  ⟨2671, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2690 (h3 : 2690 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2690 ∧ 2690 < b ∧ a + b = 2 * 2690 :=
  absurd (by decide) h3
private theorem exists_2691 (h3 : 2691 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2691 ∧ 2691 < b ∧ a + b = 2 * 2691 :=
  ⟨2689, 2693, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2692 (h3 : 2692 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2692 ∧ 2692 < b ∧ a + b = 2 * 2692 :=
  ⟨2677, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2693 (h3 : 2693 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2693 ∧ 2693 < b ∧ a + b = 2 * 2693 :=
  absurd (by decide) h3
private theorem exists_2694 (h3 : 2694 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2694 ∧ 2694 < b ∧ a + b = 2 * 2694 :=
  ⟨2689, 2699, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2695 (h3 : 2695 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2695 ∧ 2695 < b ∧ a + b = 2 * 2695 :=
  ⟨2683, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2696 (h3 : 2696 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2696 ∧ 2696 < b ∧ a + b = 2 * 2696 :=
  absurd (by decide) h3
private theorem exists_2697 (h3 : 2697 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2697 ∧ 2697 < b ∧ a + b = 2 * 2697 :=
  ⟨2687, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2698 (h3 : 2698 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2698 ∧ 2698 < b ∧ a + b = 2 * 2698 :=
  ⟨2689, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2699 (h3 : 2699 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2699 ∧ 2699 < b ∧ a + b = 2 * 2699 :=
  absurd (by decide) h3
private theorem exists_2700 (h3 : 2700 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2700 ∧ 2700 < b ∧ a + b = 2 * 2700 :=
  ⟨2693, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2701 (h3 : 2701 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2701 ∧ 2701 < b ∧ a + b = 2 * 2701 :=
  ⟨2689, 2713, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2702 (h3 : 2702 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2702 ∧ 2702 < b ∧ a + b = 2 * 2702 :=
  absurd (by decide) h3
private theorem exists_2703 (h3 : 2703 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2703 ∧ 2703 < b ∧ a + b = 2 * 2703 :=
  ⟨2699, 2707, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2704 (h3 : 2704 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2704 ∧ 2704 < b ∧ a + b = 2 * 2704 :=
  ⟨2689, 2719, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2705 (h3 : 2705 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2705 ∧ 2705 < b ∧ a + b = 2 * 2705 :=
  absurd (by decide) h3
private theorem exists_2706 (h3 : 2706 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2706 ∧ 2706 < b ∧ a + b = 2 * 2706 :=
  ⟨2699, 2713, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2707 (h3 : 2707 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2707 ∧ 2707 < b ∧ a + b = 2 * 2707 :=
  ⟨2683, 2731, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2708 (h3 : 2708 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2708 ∧ 2708 < b ∧ a + b = 2 * 2708 :=
  absurd (by decide) h3
private theorem exists_2709 (h3 : 2709 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2709 ∧ 2709 < b ∧ a + b = 2 * 2709 :=
  ⟨2707, 2711, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2710 (h3 : 2710 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2710 ∧ 2710 < b ∧ a + b = 2 * 2710 :=
  ⟨2707, 2713, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2711 (h3 : 2711 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2711 ∧ 2711 < b ∧ a + b = 2 * 2711 :=
  absurd (by decide) h3
private theorem exists_2712 (h3 : 2712 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2712 ∧ 2712 < b ∧ a + b = 2 * 2712 :=
  ⟨2711, 2713, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2713 (h3 : 2713 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2713 ∧ 2713 < b ∧ a + b = 2 * 2713 :=
  ⟨2707, 2719, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2714 (h3 : 2714 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2714 ∧ 2714 < b ∧ a + b = 2 * 2714 :=
  absurd (by decide) h3
private theorem exists_2715 (h3 : 2715 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2715 ∧ 2715 < b ∧ a + b = 2 * 2715 :=
  ⟨2711, 2719, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2716 (h3 : 2716 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2716 ∧ 2716 < b ∧ a + b = 2 * 2716 :=
  ⟨2713, 2719, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2717 (h3 : 2717 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2717 ∧ 2717 < b ∧ a + b = 2 * 2717 :=
  absurd (by decide) h3
private theorem exists_2718 (h3 : 2718 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2718 ∧ 2718 < b ∧ a + b = 2 * 2718 :=
  ⟨2707, 2729, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2719 (h3 : 2719 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2719 ∧ 2719 < b ∧ a + b = 2 * 2719 :=
  ⟨2707, 2731, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2720 (h3 : 2720 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2720 ∧ 2720 < b ∧ a + b = 2 * 2720 :=
  absurd (by decide) h3
private theorem exists_2721 (h3 : 2721 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2721 ∧ 2721 < b ∧ a + b = 2 * 2721 :=
  ⟨2713, 2729, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2722 (h3 : 2722 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2722 ∧ 2722 < b ∧ a + b = 2 * 2722 :=
  ⟨2713, 2731, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2723 (h3 : 2723 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2723 ∧ 2723 < b ∧ a + b = 2 * 2723 :=
  absurd (by decide) h3
private theorem exists_2724 (h3 : 2724 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2724 ∧ 2724 < b ∧ a + b = 2 * 2724 :=
  ⟨2719, 2729, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2725 (h3 : 2725 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2725 ∧ 2725 < b ∧ a + b = 2 * 2725 :=
  ⟨2719, 2731, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2726 (h3 : 2726 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2726 ∧ 2726 < b ∧ a + b = 2 * 2726 :=
  absurd (by decide) h3
private theorem exists_2727 (h3 : 2727 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2727 ∧ 2727 < b ∧ a + b = 2 * 2727 :=
  ⟨2713, 2741, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2728 (h3 : 2728 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2728 ∧ 2728 < b ∧ a + b = 2 * 2728 :=
  ⟨2707, 2749, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2729 (h3 : 2729 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2729 ∧ 2729 < b ∧ a + b = 2 * 2729 :=
  absurd (by decide) h3
private theorem exists_2730 (h3 : 2730 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2730 ∧ 2730 < b ∧ a + b = 2 * 2730 :=
  ⟨2729, 2731, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2731 (h3 : 2731 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2731 ∧ 2731 < b ∧ a + b = 2 * 2731 :=
  ⟨2713, 2749, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2732 (h3 : 2732 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2732 ∧ 2732 < b ∧ a + b = 2 * 2732 :=
  absurd (by decide) h3
private theorem exists_2733 (h3 : 2733 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2733 ∧ 2733 < b ∧ a + b = 2 * 2733 :=
  ⟨2713, 2753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2734 (h3 : 2734 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2734 ∧ 2734 < b ∧ a + b = 2 * 2734 :=
  ⟨2719, 2749, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2735 (h3 : 2735 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2735 ∧ 2735 < b ∧ a + b = 2 * 2735 :=
  absurd (by decide) h3
private theorem exists_2736 (h3 : 2736 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2736 ∧ 2736 < b ∧ a + b = 2 * 2736 :=
  ⟨2731, 2741, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2737 (h3 : 2737 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2737 ∧ 2737 < b ∧ a + b = 2 * 2737 :=
  ⟨2707, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2738 (h3 : 2738 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2738 ∧ 2738 < b ∧ a + b = 2 * 2738 :=
  absurd (by decide) h3
private theorem exists_2739 (h3 : 2739 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2739 ∧ 2739 < b ∧ a + b = 2 * 2739 :=
  ⟨2729, 2749, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2740 (h3 : 2740 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2740 ∧ 2740 < b ∧ a + b = 2 * 2740 :=
  ⟨2731, 2749, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2741 (h3 : 2741 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2741 ∧ 2741 < b ∧ a + b = 2 * 2741 :=
  absurd (by decide) h3
private theorem exists_2742 (h3 : 2742 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2742 ∧ 2742 < b ∧ a + b = 2 * 2742 :=
  ⟨2731, 2753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2743 (h3 : 2743 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2743 ∧ 2743 < b ∧ a + b = 2 * 2743 :=
  ⟨2719, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2744 (h3 : 2744 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2744 ∧ 2744 < b ∧ a + b = 2 * 2744 :=
  absurd (by decide) h3
private theorem exists_2745 (h3 : 2745 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2745 ∧ 2745 < b ∧ a + b = 2 * 2745 :=
  ⟨2741, 2749, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2746 (h3 : 2746 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2746 ∧ 2746 < b ∧ a + b = 2 * 2746 :=
  ⟨2689, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2747 (h3 : 2747 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2747 ∧ 2747 < b ∧ a + b = 2 * 2747 :=
  absurd (by decide) h3
private theorem exists_2748 (h3 : 2748 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2748 ∧ 2748 < b ∧ a + b = 2 * 2748 :=
  ⟨2729, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2749 (h3 : 2749 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2749 ∧ 2749 < b ∧ a + b = 2 * 2749 :=
  ⟨2731, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2750 (h3 : 2750 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2750 ∧ 2750 < b ∧ a + b = 2 * 2750 :=
  absurd (by decide) h3
private theorem exists_2751 (h3 : 2751 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2751 ∧ 2751 < b ∧ a + b = 2 * 2751 :=
  ⟨2749, 2753, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2602_2626 (n : ℕ) (hlo : 2602 ≤ n) (hhi : n ≤ 2626) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2602 h0
  · exact exists_2603 h0
  · exact exists_2604 h0
  · exact exists_2605 h0
  · exact exists_2606 h0
  · exact exists_2607 h0
  · exact exists_2608 h0
  · exact exists_2609 h0
  · exact exists_2610 h0
  · exact exists_2611 h0
  · exact exists_2612 h0
  · exact exists_2613 h0
  · exact exists_2614 h0
  · exact exists_2615 h0
  · exact exists_2616 h0
  · exact exists_2617 h0
  · exact exists_2618 h0
  · exact exists_2619 h0
  · exact exists_2620 h0
  · exact exists_2621 h0
  · exact exists_2622 h0
  · exact exists_2623 h0
  · exact exists_2624 h0
  · exact exists_2625 h0
  · exact exists_2626 h0
private theorem block_2627_2651 (n : ℕ) (hlo : 2627 ≤ n) (hhi : n ≤ 2651) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2627 h0
  · exact exists_2628 h0
  · exact exists_2629 h0
  · exact exists_2630 h0
  · exact exists_2631 h0
  · exact exists_2632 h0
  · exact exists_2633 h0
  · exact exists_2634 h0
  · exact exists_2635 h0
  · exact exists_2636 h0
  · exact exists_2637 h0
  · exact exists_2638 h0
  · exact exists_2639 h0
  · exact exists_2640 h0
  · exact exists_2641 h0
  · exact exists_2642 h0
  · exact exists_2643 h0
  · exact exists_2644 h0
  · exact exists_2645 h0
  · exact exists_2646 h0
  · exact exists_2647 h0
  · exact exists_2648 h0
  · exact exists_2649 h0
  · exact exists_2650 h0
  · exact exists_2651 h0
private theorem block_2652_2676 (n : ℕ) (hlo : 2652 ≤ n) (hhi : n ≤ 2676) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2652 h0
  · exact exists_2653 h0
  · exact exists_2654 h0
  · exact exists_2655 h0
  · exact exists_2656 h0
  · exact exists_2657 h0
  · exact exists_2658 h0
  · exact exists_2659 h0
  · exact exists_2660 h0
  · exact exists_2661 h0
  · exact exists_2662 h0
  · exact exists_2663 h0
  · exact exists_2664 h0
  · exact exists_2665 h0
  · exact exists_2666 h0
  · exact exists_2667 h0
  · exact exists_2668 h0
  · exact exists_2669 h0
  · exact exists_2670 h0
  · exact exists_2671 h0
  · exact exists_2672 h0
  · exact exists_2673 h0
  · exact exists_2674 h0
  · exact exists_2675 h0
  · exact exists_2676 h0
private theorem block_2677_2701 (n : ℕ) (hlo : 2677 ≤ n) (hhi : n ≤ 2701) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2677 h0
  · exact exists_2678 h0
  · exact exists_2679 h0
  · exact exists_2680 h0
  · exact exists_2681 h0
  · exact exists_2682 h0
  · exact exists_2683 h0
  · exact exists_2684 h0
  · exact exists_2685 h0
  · exact exists_2686 h0
  · exact exists_2687 h0
  · exact exists_2688 h0
  · exact exists_2689 h0
  · exact exists_2690 h0
  · exact exists_2691 h0
  · exact exists_2692 h0
  · exact exists_2693 h0
  · exact exists_2694 h0
  · exact exists_2695 h0
  · exact exists_2696 h0
  · exact exists_2697 h0
  · exact exists_2698 h0
  · exact exists_2699 h0
  · exact exists_2700 h0
  · exact exists_2701 h0
private theorem block_2702_2726 (n : ℕ) (hlo : 2702 ≤ n) (hhi : n ≤ 2726) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2702 h0
  · exact exists_2703 h0
  · exact exists_2704 h0
  · exact exists_2705 h0
  · exact exists_2706 h0
  · exact exists_2707 h0
  · exact exists_2708 h0
  · exact exists_2709 h0
  · exact exists_2710 h0
  · exact exists_2711 h0
  · exact exists_2712 h0
  · exact exists_2713 h0
  · exact exists_2714 h0
  · exact exists_2715 h0
  · exact exists_2716 h0
  · exact exists_2717 h0
  · exact exists_2718 h0
  · exact exists_2719 h0
  · exact exists_2720 h0
  · exact exists_2721 h0
  · exact exists_2722 h0
  · exact exists_2723 h0
  · exact exists_2724 h0
  · exact exists_2725 h0
  · exact exists_2726 h0
private theorem block_2727_2751 (n : ℕ) (hlo : 2727 ≤ n) (hhi : n ≤ 2751) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2727 h0
  · exact exists_2728 h0
  · exact exists_2729 h0
  · exact exists_2730 h0
  · exact exists_2731 h0
  · exact exists_2732 h0
  · exact exists_2733 h0
  · exact exists_2734 h0
  · exact exists_2735 h0
  · exact exists_2736 h0
  · exact exists_2737 h0
  · exact exists_2738 h0
  · exact exists_2739 h0
  · exact exists_2740 h0
  · exact exists_2741 h0
  · exact exists_2742 h0
  · exact exists_2743 h0
  · exact exists_2744 h0
  · exact exists_2745 h0
  · exact exists_2746 h0
  · exact exists_2747 h0
  · exact exists_2748 h0
  · exact exists_2749 h0
  · exact exists_2750 h0
  · exact exists_2751 h0

private theorem of_range (n : ℕ) (hlo : 2602 ≤ n) (hN : n ≤ 2751) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  rcases Nat.lt_or_ge n 2627 with h2627 | h2627
  · exact block_2602_2626 n hlo (Nat.lt_succ_iff.mp h2627) h0
  rcases Nat.lt_or_ge n 2652 with h2652 | h2652
  · exact block_2627_2651 n h2627 (Nat.lt_succ_iff.mp h2652) h0
  rcases Nat.lt_or_ge n 2677 with h2677 | h2677
  · exact block_2652_2676 n h2652 (Nat.lt_succ_iff.mp h2677) h0
  rcases Nat.lt_or_ge n 2702 with h2702 | h2702
  · exact block_2677_2701 n h2677 (Nat.lt_succ_iff.mp h2702) h0
  rcases Nat.lt_or_ge n 2727 with h2727 | h2727
  · exact block_2702_2726 n h2702 (Nat.lt_succ_iff.mp h2727) h0
  exact block_2727_2751 n h2727 hN h0

def H1 : Prop := ∀ n : ℕ, 2601 < n → n ≤ 2751 → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop := ∀ n : ℕ, 2751 < n → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2602 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2751
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
