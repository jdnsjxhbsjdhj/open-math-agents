import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2720 (cases in [2571, 2720]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2571 (ho : 2571 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2571 = p + q * 2 ^ 2 :=
  ⟨2551, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2572 (ho : 2572 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2572 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2573 (ho : 2573 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2573 = p + q * 2 ^ 2 :=
  ⟨2521, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2574 (ho : 2574 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2574 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2575 (ho : 2575 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2575 = p + q * 2 ^ 2 :=
  ⟨2531, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2576 (ho : 2576 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2576 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2577 (ho : 2577 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2577 = p + q * 2 ^ 2 :=
  ⟨2557, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2578 (ho : 2578 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2578 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2579 (ho : 2579 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2579 = p + q * 2 ^ 2 :=
  ⟨2551, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2580 (ho : 2580 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2580 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2581 (ho : 2581 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2581 = p + q * 2 ^ 2 :=
  ⟨2417, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2582 (ho : 2582 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2582 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2583 (ho : 2583 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2583 = p + q * 2 ^ 2 :=
  ⟨2539, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2584 (ho : 2584 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2584 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2585 (ho : 2585 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2585 = p + q * 2 ^ 2 :=
  ⟨2557, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2586 (ho : 2586 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2586 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2587 (ho : 2587 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2587 = p + q * 2 ^ 2 :=
  ⟨2579, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2588 (ho : 2588 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2588 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2589 (ho : 2589 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2589 = p + q * 2 ^ 2 :=
  ⟨2521, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2590 (ho : 2590 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2590 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2591 (ho : 2591 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2591 = p + q * 2 ^ 2 :=
  ⟨2579, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2592 (ho : 2592 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2592 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2593 (ho : 2593 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2593 = p + q * 2 ^ 2 :=
  ⟨2549, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2594 (ho : 2594 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2594 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2595 (ho : 2595 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2595 = p + q * 2 ^ 2 :=
  ⟨2551, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2596 (ho : 2596 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2596 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2597 (ho : 2597 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2597 = p + q * 2 ^ 2 :=
  ⟨2521, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2598 (ho : 2598 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2598 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2599 (ho : 2599 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2599 = p + q * 2 ^ 2 :=
  ⟨2591, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2600 (ho : 2600 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2600 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2601 (ho : 2601 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2601 = p + q * 2 ^ 2 :=
  ⟨2593, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2602 (ho : 2602 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2602 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2603 (ho : 2603 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2603 = p + q * 2 ^ 2 :=
  ⟨2591, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2604 (ho : 2604 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2604 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2605 (ho : 2605 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2605 = p + q * 2 ^ 2 :=
  ⟨2593, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2606 (ho : 2606 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2606 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2607 (ho : 2607 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2607 = p + q * 2 ^ 2 :=
  ⟨2579, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2608 (ho : 2608 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2608 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2609 (ho : 2609 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2609 = p + q * 2 ^ 2 :=
  ⟨2557, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2610 (ho : 2610 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2610 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2611 (ho : 2611 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2611 = p + q * 2 ^ 2 :=
  ⟨2591, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2612 (ho : 2612 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2612 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2613 (ho : 2613 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2613 = p + q * 2 ^ 2 :=
  ⟨2593, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2614 (ho : 2614 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2614 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2615 (ho : 2615 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2615 = p + q * 2 ^ 2 :=
  ⟨2539, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2616 (ho : 2616 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2616 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2617 (ho : 2617 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2617 = p + q * 2 ^ 2 :=
  ⟨2609, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2618 (ho : 2618 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2618 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2619 (ho : 2619 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2619 = p + q * 2 ^ 2 :=
  ⟨2591, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2620 (ho : 2620 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2620 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2621 (ho : 2621 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2621 = p + q * 2 ^ 2 :=
  ⟨2609, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2622 (ho : 2622 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2622 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2623 (ho : 2623 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2623 = p + q * 2 ^ 2 :=
  ⟨2579, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2624 (ho : 2624 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2624 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2625 (ho : 2625 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2625 = p + q * 2 ^ 2 :=
  ⟨2617, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2626 (ho : 2626 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2626 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2627 (ho : 2627 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2627 = p + q * 2 ^ 2 :=
  ⟨2551, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2628 (ho : 2628 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2628 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2629 (ho : 2629 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2629 = p + q * 2 ^ 2 :=
  ⟨2621, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2630 (ho : 2630 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2630 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2631 (ho : 2631 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2631 = p + q * 2 ^ 2 :=
  ⟨2579, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2632 (ho : 2632 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2632 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2633 (ho : 2633 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2633 = p + q * 2 ^ 2 :=
  ⟨2621, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2634 (ho : 2634 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2634 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2635 (ho : 2635 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2635 = p + q * 2 ^ 2 :=
  ⟨2591, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2636 (ho : 2636 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2636 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2637 (ho : 2637 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2637 = p + q * 2 ^ 2 :=
  ⟨2617, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2638 (ho : 2638 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2638 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2639 (ho : 2639 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2639 = p + q * 2 ^ 2 :=
  ⟨2467, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2640 (ho : 2640 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2640 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2641 (ho : 2641 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2641 = p + q * 2 ^ 2 :=
  ⟨2633, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2642 (ho : 2642 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2642 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2643 (ho : 2643 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2643 = p + q * 2 ^ 2 :=
  ⟨2591, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2644 (ho : 2644 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2644 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2645 (ho : 2645 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2645 = p + q * 2 ^ 2 :=
  ⟨2633, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2646 (ho : 2646 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2646 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2647 (ho : 2647 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2647 = p + q * 2 ^ 2 :=
  ⟨2579, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2648 (ho : 2648 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2648 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2649 (ho : 2649 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2649 = p + q * 2 ^ 2 :=
  ⟨2621, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2650 (ho : 2650 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2650 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2651 (ho : 2651 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2651 = p + q * 2 ^ 2 :=
  ⟨2503, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2652 (ho : 2652 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2652 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2653 (ho : 2653 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2653 = p + q * 2 ^ 2 :=
  ⟨2633, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2654 (ho : 2654 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2654 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2655 (ho : 2655 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2655 = p + q * 2 ^ 2 :=
  ⟨2647, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2656 (ho : 2656 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2656 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2657 (ho : 2657 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2657 = p + q * 2 ^ 2 :=
  ⟨2389, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2658 (ho : 2658 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2658 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2659 (ho : 2659 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2659 = p + q * 2 ^ 2 :=
  ⟨2647, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2660 (ho : 2660 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2660 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2661 (ho : 2661 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2661 = p + q * 2 ^ 2 :=
  ⟨2633, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2662 (ho : 2662 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2662 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2663 (ho : 2663 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2663 = p + q * 2 ^ 2 :=
  ⟨2539, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2664 (ho : 2664 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2664 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2665 (ho : 2665 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2665 = p + q * 2 ^ 2 :=
  ⟨2657, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2666 (ho : 2666 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2666 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2667 (ho : 2667 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2667 = p + q * 2 ^ 2 :=
  ⟨2659, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2668 (ho : 2668 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2668 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2669 (ho : 2669 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2669 = p + q * 2 ^ 2 :=
  ⟨2657, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2670 (ho : 2670 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2670 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2671 (ho : 2671 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2671 = p + q * 2 ^ 2 :=
  ⟨2663, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2672 (ho : 2672 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2672 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2673 (ho : 2673 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2673 = p + q * 2 ^ 2 :=
  ⟨2621, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2674 (ho : 2674 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2674 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2675 (ho : 2675 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2675 = p + q * 2 ^ 2 :=
  ⟨2663, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2676 (ho : 2676 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2676 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2677 (ho : 2677 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2677 = p + q * 2 ^ 2 :=
  ⟨2657, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2678 (ho : 2678 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2678 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2679 (ho : 2679 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2679 = p + q * 2 ^ 2 :=
  ⟨2671, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2680 (ho : 2680 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2680 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2681 (ho : 2681 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2681 = p + q * 2 ^ 2 :=
  ⟨2557, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2682 (ho : 2682 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2682 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2683 (ho : 2683 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2683 = p + q * 2 ^ 2 :=
  ⟨2671, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2684 (ho : 2684 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2684 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2685 (ho : 2685 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2685 = p + q * 2 ^ 2 :=
  ⟨2677, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2686 (ho : 2686 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2686 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2687 (ho : 2687 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2687 = p + q * 2 ^ 2 :=
  ⟨2659, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2688 (ho : 2688 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2688 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2689 (ho : 2689 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2689 = p + q * 2 ^ 2 :=
  ⟨2677, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2690 (ho : 2690 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2690 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2691 (ho : 2691 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2691 = p + q * 2 ^ 2 :=
  ⟨2683, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2692 (ho : 2692 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2692 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2693 (ho : 2693 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2693 = p + q * 2 ^ 2 :=
  ⟨2617, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2694 (ho : 2694 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2694 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2695 (ho : 2695 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2695 = p + q * 2 ^ 2 :=
  ⟨2687, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2696 (ho : 2696 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2696 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2697 (ho : 2697 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2697 = p + q * 2 ^ 2 :=
  ⟨2689, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2698 (ho : 2698 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2698 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2699 (ho : 2699 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2699 = p + q * 2 ^ 2 :=
  ⟨2687, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2700 (ho : 2700 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2700 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2701 (ho : 2701 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2701 = p + q * 2 ^ 2 :=
  ⟨2693, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2702 (ho : 2702 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2702 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2703 (ho : 2703 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2703 = p + q * 2 ^ 2 :=
  ⟨2683, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2704 (ho : 2704 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2704 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2705 (ho : 2705 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2705 = p + q * 2 ^ 2 :=
  ⟨2693, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2706 (ho : 2706 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2706 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2707 (ho : 2707 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2707 = p + q * 2 ^ 2 :=
  ⟨2699, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2708 (ho : 2708 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2708 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2709 (ho : 2709 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2709 = p + q * 2 ^ 2 :=
  ⟨2689, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2710 (ho : 2710 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2710 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2711 (ho : 2711 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2711 = p + q * 2 ^ 2 :=
  ⟨2699, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2712 (ho : 2712 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2712 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2713 (ho : 2713 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2713 = p + q * 2 ^ 2 :=
  ⟨2693, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2714 (ho : 2714 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2714 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2715 (ho : 2715 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2715 = p + q * 2 ^ 2 :=
  ⟨2707, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2716 (ho : 2716 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2716 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2717 (ho : 2717 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2717 = p + q * 2 ^ 2 :=
  ⟨2689, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2718 (ho : 2718 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2718 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2719 (ho : 2719 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2719 = p + q * 2 ^ 2 :=
  ⟨2711, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2720 (ho : 2720 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2720 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_2571_2595 (n : ℕ) (hlo : 2571 ≤ n) (hhi : n ≤ 2595) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2571 h0
  · exact exists_2572 h0
  · exact exists_2573 h0
  · exact exists_2574 h0
  · exact exists_2575 h0
  · exact exists_2576 h0
  · exact exists_2577 h0
  · exact exists_2578 h0
  · exact exists_2579 h0
  · exact exists_2580 h0
  · exact exists_2581 h0
  · exact exists_2582 h0
  · exact exists_2583 h0
  · exact exists_2584 h0
  · exact exists_2585 h0
  · exact exists_2586 h0
  · exact exists_2587 h0
  · exact exists_2588 h0
  · exact exists_2589 h0
  · exact exists_2590 h0
  · exact exists_2591 h0
  · exact exists_2592 h0
  · exact exists_2593 h0
  · exact exists_2594 h0
  · exact exists_2595 h0
private theorem block_2596_2620 (n : ℕ) (hlo : 2596 ≤ n) (hhi : n ≤ 2620) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2596 h0
  · exact exists_2597 h0
  · exact exists_2598 h0
  · exact exists_2599 h0
  · exact exists_2600 h0
  · exact exists_2601 h0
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
private theorem block_2621_2645 (n : ℕ) (hlo : 2621 ≤ n) (hhi : n ≤ 2645) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2621 h0
  · exact exists_2622 h0
  · exact exists_2623 h0
  · exact exists_2624 h0
  · exact exists_2625 h0
  · exact exists_2626 h0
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
private theorem block_2646_2670 (n : ℕ) (hlo : 2646 ≤ n) (hhi : n ≤ 2670) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2646 h0
  · exact exists_2647 h0
  · exact exists_2648 h0
  · exact exists_2649 h0
  · exact exists_2650 h0
  · exact exists_2651 h0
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
private theorem block_2671_2695 (n : ℕ) (hlo : 2671 ≤ n) (hhi : n ≤ 2695) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2671 h0
  · exact exists_2672 h0
  · exact exists_2673 h0
  · exact exists_2674 h0
  · exact exists_2675 h0
  · exact exists_2676 h0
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
private theorem block_2696_2720 (n : ℕ) (hlo : 2696 ≤ n) (hhi : n ≤ 2720) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2696 h0
  · exact exists_2697 h0
  · exact exists_2698 h0
  · exact exists_2699 h0
  · exact exists_2700 h0
  · exact exists_2701 h0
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

private theorem of_range (n : ℕ) (hlo : 2571 ≤ n) (hN : n ≤ 2720) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 2596 with h2596 | h2596
  · exact block_2571_2595 n hlo (Nat.lt_succ_iff.mp h2596) h0
  rcases Nat.lt_or_ge n 2621 with h2621 | h2621
  · exact block_2596_2620 n h2596 (Nat.lt_succ_iff.mp h2621) h0
  rcases Nat.lt_or_ge n 2646 with h2646 | h2646
  · exact block_2621_2645 n h2621 (Nat.lt_succ_iff.mp h2646) h0
  rcases Nat.lt_or_ge n 2671 with h2671 | h2671
  · exact block_2646_2670 n h2646 (Nat.lt_succ_iff.mp h2671) h0
  rcases Nat.lt_or_ge n 2696 with h2696 | h2696
  · exact block_2671_2695 n h2671 (Nat.lt_succ_iff.mp h2696) h0
  exact block_2696_2720 n h2696 hN h0

def H1 : Prop := ∀ n : ℕ, 2570 < n → n ≤ 2720 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 2720 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2571 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2720
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
