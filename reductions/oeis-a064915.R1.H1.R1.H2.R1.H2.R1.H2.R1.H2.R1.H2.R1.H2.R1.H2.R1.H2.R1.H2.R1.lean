import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2870 (cases in [2721, 2870]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2721 (ho : 2721 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2721 = p + q * 2 ^ 2 :=
  ⟨2713, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2722 (ho : 2722 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2722 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2723 (ho : 2723 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2723 = p + q * 2 ^ 2 :=
  ⟨2711, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2724 (ho : 2724 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2724 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2725 (ho : 2725 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2725 = p + q * 2 ^ 2 :=
  ⟨2713, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2726 (ho : 2726 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2726 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2727 (ho : 2727 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2727 = p + q * 2 ^ 2 :=
  ⟨2719, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2728 (ho : 2728 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2728 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2729 (ho : 2729 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2729 = p + q * 2 ^ 2 :=
  ⟨2677, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2730 (ho : 2730 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2730 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2731 (ho : 2731 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2731 = p + q * 2 ^ 2 :=
  ⟨2719, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2732 (ho : 2732 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2732 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2733 (ho : 2733 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2733 = p + q * 2 ^ 2 :=
  ⟨2713, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2734 (ho : 2734 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2734 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2735 (ho : 2735 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2735 = p + q * 2 ^ 2 :=
  ⟨2707, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2736 (ho : 2736 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2736 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2737 (ho : 2737 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2737 = p + q * 2 ^ 2 :=
  ⟨2729, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2738 (ho : 2738 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2738 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2739 (ho : 2739 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2739 = p + q * 2 ^ 2 :=
  ⟨2731, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2740 (ho : 2740 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2740 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2741 (ho : 2741 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2741 = p + q * 2 ^ 2 :=
  ⟨2729, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2742 (ho : 2742 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2742 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2743 (ho : 2743 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2743 = p + q * 2 ^ 2 :=
  ⟨2731, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2744 (ho : 2744 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2744 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2745 (ho : 2745 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2745 = p + q * 2 ^ 2 :=
  ⟨2693, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2746 (ho : 2746 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2746 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2747 (ho : 2747 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2747 = p + q * 2 ^ 2 :=
  ⟨2719, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2748 (ho : 2748 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2748 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2749 (ho : 2749 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2749 = p + q * 2 ^ 2 :=
  ⟨2741, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2750 (ho : 2750 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2750 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2751 (ho : 2751 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2751 = p + q * 2 ^ 2 :=
  ⟨2731, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2752 (ho : 2752 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2752 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2753 (ho : 2753 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2753 = p + q * 2 ^ 2 :=
  ⟨2741, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2754 (ho : 2754 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2754 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2755 (ho : 2755 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2755 = p + q * 2 ^ 2 :=
  ⟨2711, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2756 (ho : 2756 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2756 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2757 (ho : 2757 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2757 = p + q * 2 ^ 2 :=
  ⟨2749, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2758 (ho : 2758 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2758 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2759 (ho : 2759 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2759 = p + q * 2 ^ 2 :=
  ⟨2731, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2760 (ho : 2760 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2760 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2761 (ho : 2761 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2761 = p + q * 2 ^ 2 :=
  ⟨2753, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2762 (ho : 2762 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2762 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2763 (ho : 2763 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2763 = p + q * 2 ^ 2 :=
  ⟨2719, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2764 (ho : 2764 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2764 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2765 (ho : 2765 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2765 = p + q * 2 ^ 2 :=
  ⟨2753, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2766 (ho : 2766 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2766 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2767 (ho : 2767 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2767 = p + q * 2 ^ 2 :=
  ⟨2699, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2768 (ho : 2768 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2768 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2769 (ho : 2769 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2769 = p + q * 2 ^ 2 :=
  ⟨2749, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2770 (ho : 2770 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2770 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2771 (ho : 2771 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2771 = p + q * 2 ^ 2 :=
  ⟨2719, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2772 (ho : 2772 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2772 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2773 (ho : 2773 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2773 = p + q * 2 ^ 2 :=
  ⟨2753, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2774 (ho : 2774 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2774 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2775 (ho : 2775 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2775 = p + q * 2 ^ 2 :=
  ⟨2767, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2776 (ho : 2776 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2776 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2777 (ho : 2777 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2777 = p + q * 2 ^ 2 :=
  ⟨2749, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2778 (ho : 2778 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2778 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2779 (ho : 2779 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2779 = p + q * 2 ^ 2 :=
  ⟨2767, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2780 (ho : 2780 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2780 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2781 (ho : 2781 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2781 = p + q * 2 ^ 2 :=
  ⟨2753, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2782 (ho : 2782 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2782 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2783 (ho : 2783 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2783 = p + q * 2 ^ 2 :=
  ⟨2731, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2784 (ho : 2784 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2784 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2785 (ho : 2785 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2785 = p + q * 2 ^ 2 :=
  ⟨2777, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2786 (ho : 2786 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2786 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2787 (ho : 2787 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2787 = p + q * 2 ^ 2 :=
  ⟨2767, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2788 (ho : 2788 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2788 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2789 (ho : 2789 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2789 = p + q * 2 ^ 2 :=
  ⟨2777, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2790 (ho : 2790 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2790 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2791 (ho : 2791 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2791 = p + q * 2 ^ 2 :=
  ⟨2699, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2792 (ho : 2792 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2792 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2793 (ho : 2793 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2793 = p + q * 2 ^ 2 :=
  ⟨2749, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2794 (ho : 2794 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2794 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2795 (ho : 2795 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2795 = p + q * 2 ^ 2 :=
  ⟨2767, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2796 (ho : 2796 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2796 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2797 (ho : 2797 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2797 = p + q * 2 ^ 2 :=
  ⟨2789, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2798 (ho : 2798 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2798 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2799 (ho : 2799 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2799 = p + q * 2 ^ 2 :=
  ⟨2791, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2800 (ho : 2800 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2800 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2801 (ho : 2801 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2801 = p + q * 2 ^ 2 :=
  ⟨2789, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2802 (ho : 2802 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2802 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2803 (ho : 2803 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2803 = p + q * 2 ^ 2 :=
  ⟨2791, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2804 (ho : 2804 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2804 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2805 (ho : 2805 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2805 = p + q * 2 ^ 2 :=
  ⟨2797, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2806 (ho : 2806 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2806 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2807 (ho : 2807 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2807 = p + q * 2 ^ 2 :=
  ⟨2731, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2808 (ho : 2808 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2808 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2809 (ho : 2809 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2809 = p + q * 2 ^ 2 :=
  ⟨2801, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2810 (ho : 2810 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2810 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2811 (ho : 2811 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2811 = p + q * 2 ^ 2 :=
  ⟨2803, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2812 (ho : 2812 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2812 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2813 (ho : 2813 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2813 = p + q * 2 ^ 2 :=
  ⟨2801, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2814 (ho : 2814 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2814 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2815 (ho : 2815 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2815 = p + q * 2 ^ 2 :=
  ⟨2803, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2816 (ho : 2816 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2816 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2817 (ho : 2817 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2817 = p + q * 2 ^ 2 :=
  ⟨2797, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2818 (ho : 2818 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2818 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2819 (ho : 2819 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2819 = p + q * 2 ^ 2 :=
  ⟨2791, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2820 (ho : 2820 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2820 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2821 (ho : 2821 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2821 = p + q * 2 ^ 2 :=
  ⟨2801, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2822 (ho : 2822 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2822 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2823 (ho : 2823 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2823 = p + q * 2 ^ 2 :=
  ⟨2803, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2824 (ho : 2824 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2824 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2825 (ho : 2825 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2825 = p + q * 2 ^ 2 :=
  ⟨2797, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2826 (ho : 2826 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2826 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2827 (ho : 2827 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2827 = p + q * 2 ^ 2 :=
  ⟨2819, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2828 (ho : 2828 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2828 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2829 (ho : 2829 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2829 = p + q * 2 ^ 2 :=
  ⟨2801, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2830 (ho : 2830 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2830 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2831 (ho : 2831 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2831 = p + q * 2 ^ 2 :=
  ⟨2819, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2832 (ho : 2832 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2832 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2833 (ho : 2833 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2833 = p + q * 2 ^ 2 :=
  ⟨2789, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2834 (ho : 2834 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2834 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2835 (ho : 2835 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2835 = p + q * 2 ^ 2 :=
  ⟨2791, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2836 (ho : 2836 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2836 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2837 (ho : 2837 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2837 = p + q * 2 ^ 2 :=
  ⟨2713, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2838 (ho : 2838 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2838 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2839 (ho : 2839 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2839 = p + q * 2 ^ 2 :=
  ⟨2819, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2840 (ho : 2840 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2840 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2841 (ho : 2841 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2841 = p + q * 2 ^ 2 :=
  ⟨2833, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2842 (ho : 2842 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2842 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2843 (ho : 2843 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2843 = p + q * 2 ^ 2 :=
  ⟨2791, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2844 (ho : 2844 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2844 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2845 (ho : 2845 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2845 = p + q * 2 ^ 2 :=
  ⟨2837, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2846 (ho : 2846 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2846 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2847 (ho : 2847 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2847 = p + q * 2 ^ 2 :=
  ⟨2819, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2848 (ho : 2848 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2848 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2849 (ho : 2849 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2849 = p + q * 2 ^ 2 :=
  ⟨2837, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2850 (ho : 2850 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2850 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2851 (ho : 2851 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2851 = p + q * 2 ^ 2 :=
  ⟨2843, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2852 (ho : 2852 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2852 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2853 (ho : 2853 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2853 = p + q * 2 ^ 2 :=
  ⟨2833, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2854 (ho : 2854 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2854 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2855 (ho : 2855 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2855 = p + q * 2 ^ 2 :=
  ⟨2843, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2856 (ho : 2856 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2856 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2857 (ho : 2857 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2857 = p + q * 2 ^ 2 :=
  ⟨2837, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2858 (ho : 2858 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2858 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2859 (ho : 2859 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2859 = p + q * 2 ^ 2 :=
  ⟨2851, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2860 (ho : 2860 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2860 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2861 (ho : 2861 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2861 = p + q * 2 ^ 2 :=
  ⟨2833, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2862 (ho : 2862 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2862 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2863 (ho : 2863 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2863 = p + q * 2 ^ 2 :=
  ⟨2851, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2864 (ho : 2864 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2864 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2865 (ho : 2865 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2865 = p + q * 2 ^ 2 :=
  ⟨2857, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2866 (ho : 2866 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2866 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2867 (ho : 2867 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2867 = p + q * 2 ^ 2 :=
  ⟨2791, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2868 (ho : 2868 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2868 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2869 (ho : 2869 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2869 = p + q * 2 ^ 2 :=
  ⟨2861, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2870 (ho : 2870 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2870 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_2721_2745 (n : ℕ) (hlo : 2721 ≤ n) (hhi : n ≤ 2745) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2721 h0
  · exact exists_2722 h0
  · exact exists_2723 h0
  · exact exists_2724 h0
  · exact exists_2725 h0
  · exact exists_2726 h0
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
private theorem block_2746_2770 (n : ℕ) (hlo : 2746 ≤ n) (hhi : n ≤ 2770) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2746 h0
  · exact exists_2747 h0
  · exact exists_2748 h0
  · exact exists_2749 h0
  · exact exists_2750 h0
  · exact exists_2751 h0
  · exact exists_2752 h0
  · exact exists_2753 h0
  · exact exists_2754 h0
  · exact exists_2755 h0
  · exact exists_2756 h0
  · exact exists_2757 h0
  · exact exists_2758 h0
  · exact exists_2759 h0
  · exact exists_2760 h0
  · exact exists_2761 h0
  · exact exists_2762 h0
  · exact exists_2763 h0
  · exact exists_2764 h0
  · exact exists_2765 h0
  · exact exists_2766 h0
  · exact exists_2767 h0
  · exact exists_2768 h0
  · exact exists_2769 h0
  · exact exists_2770 h0
private theorem block_2771_2795 (n : ℕ) (hlo : 2771 ≤ n) (hhi : n ≤ 2795) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2771 h0
  · exact exists_2772 h0
  · exact exists_2773 h0
  · exact exists_2774 h0
  · exact exists_2775 h0
  · exact exists_2776 h0
  · exact exists_2777 h0
  · exact exists_2778 h0
  · exact exists_2779 h0
  · exact exists_2780 h0
  · exact exists_2781 h0
  · exact exists_2782 h0
  · exact exists_2783 h0
  · exact exists_2784 h0
  · exact exists_2785 h0
  · exact exists_2786 h0
  · exact exists_2787 h0
  · exact exists_2788 h0
  · exact exists_2789 h0
  · exact exists_2790 h0
  · exact exists_2791 h0
  · exact exists_2792 h0
  · exact exists_2793 h0
  · exact exists_2794 h0
  · exact exists_2795 h0
private theorem block_2796_2820 (n : ℕ) (hlo : 2796 ≤ n) (hhi : n ≤ 2820) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2796 h0
  · exact exists_2797 h0
  · exact exists_2798 h0
  · exact exists_2799 h0
  · exact exists_2800 h0
  · exact exists_2801 h0
  · exact exists_2802 h0
  · exact exists_2803 h0
  · exact exists_2804 h0
  · exact exists_2805 h0
  · exact exists_2806 h0
  · exact exists_2807 h0
  · exact exists_2808 h0
  · exact exists_2809 h0
  · exact exists_2810 h0
  · exact exists_2811 h0
  · exact exists_2812 h0
  · exact exists_2813 h0
  · exact exists_2814 h0
  · exact exists_2815 h0
  · exact exists_2816 h0
  · exact exists_2817 h0
  · exact exists_2818 h0
  · exact exists_2819 h0
  · exact exists_2820 h0
private theorem block_2821_2845 (n : ℕ) (hlo : 2821 ≤ n) (hhi : n ≤ 2845) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2821 h0
  · exact exists_2822 h0
  · exact exists_2823 h0
  · exact exists_2824 h0
  · exact exists_2825 h0
  · exact exists_2826 h0
  · exact exists_2827 h0
  · exact exists_2828 h0
  · exact exists_2829 h0
  · exact exists_2830 h0
  · exact exists_2831 h0
  · exact exists_2832 h0
  · exact exists_2833 h0
  · exact exists_2834 h0
  · exact exists_2835 h0
  · exact exists_2836 h0
  · exact exists_2837 h0
  · exact exists_2838 h0
  · exact exists_2839 h0
  · exact exists_2840 h0
  · exact exists_2841 h0
  · exact exists_2842 h0
  · exact exists_2843 h0
  · exact exists_2844 h0
  · exact exists_2845 h0
private theorem block_2846_2870 (n : ℕ) (hlo : 2846 ≤ n) (hhi : n ≤ 2870) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2846 h0
  · exact exists_2847 h0
  · exact exists_2848 h0
  · exact exists_2849 h0
  · exact exists_2850 h0
  · exact exists_2851 h0
  · exact exists_2852 h0
  · exact exists_2853 h0
  · exact exists_2854 h0
  · exact exists_2855 h0
  · exact exists_2856 h0
  · exact exists_2857 h0
  · exact exists_2858 h0
  · exact exists_2859 h0
  · exact exists_2860 h0
  · exact exists_2861 h0
  · exact exists_2862 h0
  · exact exists_2863 h0
  · exact exists_2864 h0
  · exact exists_2865 h0
  · exact exists_2866 h0
  · exact exists_2867 h0
  · exact exists_2868 h0
  · exact exists_2869 h0
  · exact exists_2870 h0

private theorem of_range (n : ℕ) (hlo : 2721 ≤ n) (hN : n ≤ 2870) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 2746 with h2746 | h2746
  · exact block_2721_2745 n hlo (Nat.lt_succ_iff.mp h2746) h0
  rcases Nat.lt_or_ge n 2771 with h2771 | h2771
  · exact block_2746_2770 n h2746 (Nat.lt_succ_iff.mp h2771) h0
  rcases Nat.lt_or_ge n 2796 with h2796 | h2796
  · exact block_2771_2795 n h2771 (Nat.lt_succ_iff.mp h2796) h0
  rcases Nat.lt_or_ge n 2821 with h2821 | h2821
  · exact block_2796_2820 n h2796 (Nat.lt_succ_iff.mp h2821) h0
  rcases Nat.lt_or_ge n 2846 with h2846 | h2846
  · exact block_2821_2845 n h2821 (Nat.lt_succ_iff.mp h2846) h0
  exact block_2846_2870 n h2846 hN h0

def H1 : Prop := ∀ n : ℕ, 2720 < n → n ≤ 2870 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 2870 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2721 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2870
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
