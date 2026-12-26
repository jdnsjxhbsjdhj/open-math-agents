import OMAReductions.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154723.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2901 (cases in [2752, 2901]). -/

namespace OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a154723

private theorem exists_2752 (h3 : 2752 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2752 ∧ 2752 < b ∧ a + b = 2 * 2752 :=
  ⟨2713, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2753 (h3 : 2753 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2753 ∧ 2753 < b ∧ a + b = 2 * 2753 :=
  absurd (by decide) h3
private theorem exists_2754 (h3 : 2754 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2754 ∧ 2754 < b ∧ a + b = 2 * 2754 :=
  ⟨2741, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2755 (h3 : 2755 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2755 ∧ 2755 < b ∧ a + b = 2 * 2755 :=
  ⟨2719, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2756 (h3 : 2756 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2756 ∧ 2756 < b ∧ a + b = 2 * 2756 :=
  absurd (by decide) h3
private theorem exists_2757 (h3 : 2757 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2757 ∧ 2757 < b ∧ a + b = 2 * 2757 :=
  ⟨2713, 2801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2758 (h3 : 2758 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2758 ∧ 2758 < b ∧ a + b = 2 * 2758 :=
  ⟨2749, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2759 (h3 : 2759 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2759 ∧ 2759 < b ∧ a + b = 2 * 2759 :=
  absurd (by decide) h3
private theorem exists_2760 (h3 : 2760 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2760 ∧ 2760 < b ∧ a + b = 2 * 2760 :=
  ⟨2753, 2767, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2761 (h3 : 2761 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2761 ∧ 2761 < b ∧ a + b = 2 * 2761 :=
  ⟨2731, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2762 (h3 : 2762 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2762 ∧ 2762 < b ∧ a + b = 2 * 2762 :=
  absurd (by decide) h3
private theorem exists_2763 (h3 : 2763 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2763 ∧ 2763 < b ∧ a + b = 2 * 2763 :=
  ⟨2749, 2777, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2764 (h3 : 2764 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2764 ∧ 2764 < b ∧ a + b = 2 * 2764 :=
  ⟨2731, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2765 (h3 : 2765 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2765 ∧ 2765 < b ∧ a + b = 2 * 2765 :=
  absurd (by decide) h3
private theorem exists_2766 (h3 : 2766 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2766 ∧ 2766 < b ∧ a + b = 2 * 2766 :=
  ⟨2741, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2767 (h3 : 2767 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2767 ∧ 2767 < b ∧ a + b = 2 * 2767 :=
  ⟨2731, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2768 (h3 : 2768 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2768 ∧ 2768 < b ∧ a + b = 2 * 2768 :=
  absurd (by decide) h3
private theorem exists_2769 (h3 : 2769 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2769 ∧ 2769 < b ∧ a + b = 2 * 2769 :=
  ⟨2749, 2789, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2770 (h3 : 2770 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2770 ∧ 2770 < b ∧ a + b = 2 * 2770 :=
  ⟨2749, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2771 (h3 : 2771 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2771 ∧ 2771 < b ∧ a + b = 2 * 2771 :=
  absurd (by decide) h3
private theorem exists_2772 (h3 : 2772 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2772 ∧ 2772 < b ∧ a + b = 2 * 2772 :=
  ⟨2767, 2777, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2773 (h3 : 2773 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2773 ∧ 2773 < b ∧ a + b = 2 * 2773 :=
  ⟨2749, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2774 (h3 : 2774 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2774 ∧ 2774 < b ∧ a + b = 2 * 2774 :=
  absurd (by decide) h3
private theorem exists_2775 (h3 : 2775 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2775 ∧ 2775 < b ∧ a + b = 2 * 2775 :=
  ⟨2753, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2776 (h3 : 2776 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2776 ∧ 2776 < b ∧ a + b = 2 * 2776 :=
  ⟨2749, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2777 (h3 : 2777 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2777 ∧ 2777 < b ∧ a + b = 2 * 2777 :=
  absurd (by decide) h3
private theorem exists_2778 (h3 : 2778 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2778 ∧ 2778 < b ∧ a + b = 2 * 2778 :=
  ⟨2767, 2789, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2779 (h3 : 2779 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2779 ∧ 2779 < b ∧ a + b = 2 * 2779 :=
  ⟨2767, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2780 (h3 : 2780 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2780 ∧ 2780 < b ∧ a + b = 2 * 2780 :=
  absurd (by decide) h3
private theorem exists_2781 (h3 : 2781 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2781 ∧ 2781 < b ∧ a + b = 2 * 2781 :=
  ⟨2729, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2782 (h3 : 2782 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2782 ∧ 2782 < b ∧ a + b = 2 * 2782 :=
  ⟨2767, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2783 (h3 : 2783 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2783 ∧ 2783 < b ∧ a + b = 2 * 2783 :=
  absurd (by decide) h3
private theorem exists_2784 (h3 : 2784 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2784 ∧ 2784 < b ∧ a + b = 2 * 2784 :=
  ⟨2777, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2785 (h3 : 2785 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2785 ∧ 2785 < b ∧ a + b = 2 * 2785 :=
  ⟨2767, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2786 (h3 : 2786 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2786 ∧ 2786 < b ∧ a + b = 2 * 2786 :=
  absurd (by decide) h3
private theorem exists_2787 (h3 : 2787 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2787 ∧ 2787 < b ∧ a + b = 2 * 2787 :=
  ⟨2777, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2788 (h3 : 2788 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2788 ∧ 2788 < b ∧ a + b = 2 * 2788 :=
  ⟨2719, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2789 (h3 : 2789 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2789 ∧ 2789 < b ∧ a + b = 2 * 2789 :=
  absurd (by decide) h3
private theorem exists_2790 (h3 : 2790 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2790 ∧ 2790 < b ∧ a + b = 2 * 2790 :=
  ⟨2789, 2791, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2791 (h3 : 2791 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2791 ∧ 2791 < b ∧ a + b = 2 * 2791 :=
  ⟨2749, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2792 (h3 : 2792 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2792 ∧ 2792 < b ∧ a + b = 2 * 2792 :=
  absurd (by decide) h3
private theorem exists_2793 (h3 : 2793 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2793 ∧ 2793 < b ∧ a + b = 2 * 2793 :=
  ⟨2789, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2794 (h3 : 2794 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2794 ∧ 2794 < b ∧ a + b = 2 * 2794 :=
  ⟨2791, 2797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2795 (h3 : 2795 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2795 ∧ 2795 < b ∧ a + b = 2 * 2795 :=
  absurd (by decide) h3
private theorem exists_2796 (h3 : 2796 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2796 ∧ 2796 < b ∧ a + b = 2 * 2796 :=
  ⟨2791, 2801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2797 (h3 : 2797 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2797 ∧ 2797 < b ∧ a + b = 2 * 2797 :=
  ⟨2791, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2798 (h3 : 2798 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2798 ∧ 2798 < b ∧ a + b = 2 * 2798 :=
  absurd (by decide) h3
private theorem exists_2799 (h3 : 2799 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2799 ∧ 2799 < b ∧ a + b = 2 * 2799 :=
  ⟨2797, 2801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2800 (h3 : 2800 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2800 ∧ 2800 < b ∧ a + b = 2 * 2800 :=
  ⟨2797, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2801 (h3 : 2801 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2801 ∧ 2801 < b ∧ a + b = 2 * 2801 :=
  absurd (by decide) h3
private theorem exists_2802 (h3 : 2802 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2802 ∧ 2802 < b ∧ a + b = 2 * 2802 :=
  ⟨2801, 2803, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2803 (h3 : 2803 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2803 ∧ 2803 < b ∧ a + b = 2 * 2803 :=
  ⟨2749, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2804 (h3 : 2804 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2804 ∧ 2804 < b ∧ a + b = 2 * 2804 :=
  absurd (by decide) h3
private theorem exists_2805 (h3 : 2805 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2805 ∧ 2805 < b ∧ a + b = 2 * 2805 :=
  ⟨2791, 2819, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2806 (h3 : 2806 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2806 ∧ 2806 < b ∧ a + b = 2 * 2806 :=
  ⟨2659, 2953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2807 (h3 : 2807 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2807 ∧ 2807 < b ∧ a + b = 2 * 2807 :=
  absurd (by decide) h3
private theorem exists_2808 (h3 : 2808 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2808 ∧ 2808 < b ∧ a + b = 2 * 2808 :=
  ⟨2797, 2819, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2809 (h3 : 2809 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2809 ∧ 2809 < b ∧ a + b = 2 * 2809 :=
  ⟨2767, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2810 (h3 : 2810 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2810 ∧ 2810 < b ∧ a + b = 2 * 2810 :=
  absurd (by decide) h3
private theorem exists_2811 (h3 : 2811 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2811 ∧ 2811 < b ∧ a + b = 2 * 2811 :=
  ⟨2803, 2819, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2812 (h3 : 2812 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2812 ∧ 2812 < b ∧ a + b = 2 * 2812 :=
  ⟨2791, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2813 (h3 : 2813 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2813 ∧ 2813 < b ∧ a + b = 2 * 2813 :=
  absurd (by decide) h3
private theorem exists_2814 (h3 : 2814 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2814 ∧ 2814 < b ∧ a + b = 2 * 2814 :=
  ⟨2791, 2837, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2815 (h3 : 2815 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2815 ∧ 2815 < b ∧ a + b = 2 * 2815 :=
  ⟨2797, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2816 (h3 : 2816 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2816 ∧ 2816 < b ∧ a + b = 2 * 2816 :=
  absurd (by decide) h3
private theorem exists_2817 (h3 : 2817 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2817 ∧ 2817 < b ∧ a + b = 2 * 2817 :=
  ⟨2801, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2818 (h3 : 2818 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2818 ∧ 2818 < b ∧ a + b = 2 * 2818 :=
  ⟨2803, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2819 (h3 : 2819 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2819 ∧ 2819 < b ∧ a + b = 2 * 2819 :=
  absurd (by decide) h3
private theorem exists_2820 (h3 : 2820 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2820 ∧ 2820 < b ∧ a + b = 2 * 2820 :=
  ⟨2803, 2837, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2821 (h3 : 2821 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2821 ∧ 2821 < b ∧ a + b = 2 * 2821 :=
  ⟨2791, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2822 (h3 : 2822 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2822 ∧ 2822 < b ∧ a + b = 2 * 2822 :=
  absurd (by decide) h3
private theorem exists_2823 (h3 : 2823 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2823 ∧ 2823 < b ∧ a + b = 2 * 2823 :=
  ⟨2803, 2843, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2824 (h3 : 2824 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2824 ∧ 2824 < b ∧ a + b = 2 * 2824 :=
  ⟨2797, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2825 (h3 : 2825 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2825 ∧ 2825 < b ∧ a + b = 2 * 2825 :=
  absurd (by decide) h3
private theorem exists_2826 (h3 : 2826 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2826 ∧ 2826 < b ∧ a + b = 2 * 2826 :=
  ⟨2819, 2833, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2827 (h3 : 2827 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2827 ∧ 2827 < b ∧ a + b = 2 * 2827 :=
  ⟨2803, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2828 (h3 : 2828 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2828 ∧ 2828 < b ∧ a + b = 2 * 2828 :=
  absurd (by decide) h3
private theorem exists_2829 (h3 : 2829 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2829 ∧ 2829 < b ∧ a + b = 2 * 2829 :=
  ⟨2801, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2830 (h3 : 2830 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2830 ∧ 2830 < b ∧ a + b = 2 * 2830 :=
  ⟨2803, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2831 (h3 : 2831 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2831 ∧ 2831 < b ∧ a + b = 2 * 2831 :=
  absurd (by decide) h3
private theorem exists_2832 (h3 : 2832 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2832 ∧ 2832 < b ∧ a + b = 2 * 2832 :=
  ⟨2803, 2861, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2833 (h3 : 2833 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2833 ∧ 2833 < b ∧ a + b = 2 * 2833 :=
  ⟨2749, 2917, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2834 (h3 : 2834 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2834 ∧ 2834 < b ∧ a + b = 2 * 2834 :=
  absurd (by decide) h3
private theorem exists_2835 (h3 : 2835 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2835 ∧ 2835 < b ∧ a + b = 2 * 2835 :=
  ⟨2833, 2837, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2836 (h3 : 2836 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2836 ∧ 2836 < b ∧ a + b = 2 * 2836 :=
  ⟨2719, 2953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2837 (h3 : 2837 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2837 ∧ 2837 < b ∧ a + b = 2 * 2837 :=
  absurd (by decide) h3
private theorem exists_2838 (h3 : 2838 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2838 ∧ 2838 < b ∧ a + b = 2 * 2838 :=
  ⟨2833, 2843, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2839 (h3 : 2839 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2839 ∧ 2839 < b ∧ a + b = 2 * 2839 :=
  ⟨2791, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2840 (h3 : 2840 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2840 ∧ 2840 < b ∧ a + b = 2 * 2840 :=
  absurd (by decide) h3
private theorem exists_2841 (h3 : 2841 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2841 ∧ 2841 < b ∧ a + b = 2 * 2841 :=
  ⟨2803, 2879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2842 (h3 : 2842 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2842 ∧ 2842 < b ∧ a + b = 2 * 2842 :=
  ⟨2833, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2843 (h3 : 2843 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2843 ∧ 2843 < b ∧ a + b = 2 * 2843 :=
  absurd (by decide) h3
private theorem exists_2844 (h3 : 2844 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2844 ∧ 2844 < b ∧ a + b = 2 * 2844 :=
  ⟨2837, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2845 (h3 : 2845 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2845 ∧ 2845 < b ∧ a + b = 2 * 2845 :=
  ⟨2833, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2846 (h3 : 2846 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2846 ∧ 2846 < b ∧ a + b = 2 * 2846 :=
  absurd (by decide) h3
private theorem exists_2847 (h3 : 2847 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2847 ∧ 2847 < b ∧ a + b = 2 * 2847 :=
  ⟨2843, 2851, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2848 (h3 : 2848 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2848 ∧ 2848 < b ∧ a + b = 2 * 2848 :=
  ⟨2677, 3019, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2849 (h3 : 2849 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2849 ∧ 2849 < b ∧ a + b = 2 * 2849 :=
  absurd (by decide) h3
private theorem exists_2850 (h3 : 2850 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2850 ∧ 2850 < b ∧ a + b = 2 * 2850 :=
  ⟨2843, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2851 (h3 : 2851 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2851 ∧ 2851 < b ∧ a + b = 2 * 2851 :=
  ⟨2749, 2953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2852 (h3 : 2852 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2852 ∧ 2852 < b ∧ a + b = 2 * 2852 :=
  absurd (by decide) h3
private theorem exists_2853 (h3 : 2853 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2853 ∧ 2853 < b ∧ a + b = 2 * 2853 :=
  ⟨2819, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2854 (h3 : 2854 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2854 ∧ 2854 < b ∧ a + b = 2 * 2854 :=
  ⟨2851, 2857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2855 (h3 : 2855 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2855 ∧ 2855 < b ∧ a + b = 2 * 2855 :=
  absurd (by decide) h3
private theorem exists_2856 (h3 : 2856 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2856 ∧ 2856 < b ∧ a + b = 2 * 2856 :=
  ⟨2851, 2861, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2857 (h3 : 2857 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2857 ∧ 2857 < b ∧ a + b = 2 * 2857 :=
  ⟨2797, 2917, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2858 (h3 : 2858 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2858 ∧ 2858 < b ∧ a + b = 2 * 2858 :=
  absurd (by decide) h3
private theorem exists_2859 (h3 : 2859 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2859 ∧ 2859 < b ∧ a + b = 2 * 2859 :=
  ⟨2857, 2861, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2860 (h3 : 2860 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2860 ∧ 2860 < b ∧ a + b = 2 * 2860 :=
  ⟨2833, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2861 (h3 : 2861 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2861 ∧ 2861 < b ∧ a + b = 2 * 2861 :=
  absurd (by decide) h3
private theorem exists_2862 (h3 : 2862 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2862 ∧ 2862 < b ∧ a + b = 2 * 2862 :=
  ⟨2837, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2863 (h3 : 2863 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2863 ∧ 2863 < b ∧ a + b = 2 * 2863 :=
  ⟨2707, 3019, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2864 (h3 : 2864 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2864 ∧ 2864 < b ∧ a + b = 2 * 2864 :=
  absurd (by decide) h3
private theorem exists_2865 (h3 : 2865 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2865 ∧ 2865 < b ∧ a + b = 2 * 2865 :=
  ⟨2851, 2879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2866 (h3 : 2866 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2866 ∧ 2866 < b ∧ a + b = 2 * 2866 :=
  ⟨2731, 3001, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2867 (h3 : 2867 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2867 ∧ 2867 < b ∧ a + b = 2 * 2867 :=
  absurd (by decide) h3
private theorem exists_2868 (h3 : 2868 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2868 ∧ 2868 < b ∧ a + b = 2 * 2868 :=
  ⟨2857, 2879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2869 (h3 : 2869 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2869 ∧ 2869 < b ∧ a + b = 2 * 2869 :=
  ⟨2851, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2870 (h3 : 2870 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2870 ∧ 2870 < b ∧ a + b = 2 * 2870 :=
  absurd (by decide) h3
private theorem exists_2871 (h3 : 2871 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2871 ∧ 2871 < b ∧ a + b = 2 * 2871 :=
  ⟨2833, 2909, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2872 (h3 : 2872 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2872 ∧ 2872 < b ∧ a + b = 2 * 2872 :=
  ⟨2857, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2873 (h3 : 2873 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2873 ∧ 2873 < b ∧ a + b = 2 * 2873 :=
  absurd (by decide) h3
private theorem exists_2874 (h3 : 2874 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2874 ∧ 2874 < b ∧ a + b = 2 * 2874 :=
  ⟨2861, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2875 (h3 : 2875 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2875 ∧ 2875 < b ∧ a + b = 2 * 2875 :=
  ⟨2833, 2917, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2876 (h3 : 2876 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2876 ∧ 2876 < b ∧ a + b = 2 * 2876 :=
  absurd (by decide) h3
private theorem exists_2877 (h3 : 2877 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2877 ∧ 2877 < b ∧ a + b = 2 * 2877 :=
  ⟨2857, 2897, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2878 (h3 : 2878 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2878 ∧ 2878 < b ∧ a + b = 2 * 2878 :=
  ⟨2803, 2953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2879 (h3 : 2879 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2879 ∧ 2879 < b ∧ a + b = 2 * 2879 :=
  absurd (by decide) h3
private theorem exists_2880 (h3 : 2880 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2880 ∧ 2880 < b ∧ a + b = 2 * 2880 :=
  ⟨2857, 2903, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2881 (h3 : 2881 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2881 ∧ 2881 < b ∧ a + b = 2 * 2881 :=
  ⟨2791, 2971, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2882 (h3 : 2882 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2882 ∧ 2882 < b ∧ a + b = 2 * 2882 :=
  absurd (by decide) h3
private theorem exists_2883 (h3 : 2883 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2883 ∧ 2883 < b ∧ a + b = 2 * 2883 :=
  ⟨2879, 2887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2884 (h3 : 2884 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2884 ∧ 2884 < b ∧ a + b = 2 * 2884 :=
  ⟨2851, 2917, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2885 (h3 : 2885 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2885 ∧ 2885 < b ∧ a + b = 2 * 2885 :=
  absurd (by decide) h3
private theorem exists_2886 (h3 : 2886 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2886 ∧ 2886 < b ∧ a + b = 2 * 2886 :=
  ⟨2833, 2939, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2887 (h3 : 2887 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2887 ∧ 2887 < b ∧ a + b = 2 * 2887 :=
  ⟨2857, 2917, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2888 (h3 : 2888 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2888 ∧ 2888 < b ∧ a + b = 2 * 2888 :=
  absurd (by decide) h3
private theorem exists_2889 (h3 : 2889 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2889 ∧ 2889 < b ∧ a + b = 2 * 2889 :=
  ⟨2861, 2917, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2890 (h3 : 2890 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2890 ∧ 2890 < b ∧ a + b = 2 * 2890 :=
  ⟨2731, 3049, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2891 (h3 : 2891 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2891 ∧ 2891 < b ∧ a + b = 2 * 2891 :=
  absurd (by decide) h3
private theorem exists_2892 (h3 : 2892 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2892 ∧ 2892 < b ∧ a + b = 2 * 2892 :=
  ⟨2887, 2897, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2893 (h3 : 2893 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2893 ∧ 2893 < b ∧ a + b = 2 * 2893 :=
  ⟨2833, 2953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2894 (h3 : 2894 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2894 ∧ 2894 < b ∧ a + b = 2 * 2894 :=
  absurd (by decide) h3
private theorem exists_2895 (h3 : 2895 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2895 ∧ 2895 < b ∧ a + b = 2 * 2895 :=
  ⟨2887, 2903, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2896 (h3 : 2896 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2896 ∧ 2896 < b ∧ a + b = 2 * 2896 :=
  ⟨2791, 3001, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2897 (h3 : 2897 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2897 ∧ 2897 < b ∧ a + b = 2 * 2897 :=
  absurd (by decide) h3
private theorem exists_2898 (h3 : 2898 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2898 ∧ 2898 < b ∧ a + b = 2 * 2898 :=
  ⟨2887, 2909, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2899 (h3 : 2899 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2899 ∧ 2899 < b ∧ a + b = 2 * 2899 :=
  ⟨2797, 3001, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2900 (h3 : 2900 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2900 ∧ 2900 < b ∧ a + b = 2 * 2900 :=
  absurd (by decide) h3
private theorem exists_2901 (h3 : 2901 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2901 ∧ 2901 < b ∧ a + b = 2 * 2901 :=
  ⟨2833, 2969, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2752_2776 (n : ℕ) (hlo : 2752 ≤ n) (hhi : n ≤ 2776) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2771 h0
  · exact exists_2772 h0
  · exact exists_2773 h0
  · exact exists_2774 h0
  · exact exists_2775 h0
  · exact exists_2776 h0
private theorem block_2777_2801 (n : ℕ) (hlo : 2777 ≤ n) (hhi : n ≤ 2801) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2796 h0
  · exact exists_2797 h0
  · exact exists_2798 h0
  · exact exists_2799 h0
  · exact exists_2800 h0
  · exact exists_2801 h0
private theorem block_2802_2826 (n : ℕ) (hlo : 2802 ≤ n) (hhi : n ≤ 2826) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2821 h0
  · exact exists_2822 h0
  · exact exists_2823 h0
  · exact exists_2824 h0
  · exact exists_2825 h0
  · exact exists_2826 h0
private theorem block_2827_2851 (n : ℕ) (hlo : 2827 ≤ n) (hhi : n ≤ 2851) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2846 h0
  · exact exists_2847 h0
  · exact exists_2848 h0
  · exact exists_2849 h0
  · exact exists_2850 h0
  · exact exists_2851 h0
private theorem block_2852_2876 (n : ℕ) (hlo : 2852 ≤ n) (hhi : n ≤ 2876) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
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
  · exact exists_2871 h0
  · exact exists_2872 h0
  · exact exists_2873 h0
  · exact exists_2874 h0
  · exact exists_2875 h0
  · exact exists_2876 h0
private theorem block_2877_2901 (n : ℕ) (hlo : 2877 ≤ n) (hhi : n ≤ 2901) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2877 h0
  · exact exists_2878 h0
  · exact exists_2879 h0
  · exact exists_2880 h0
  · exact exists_2881 h0
  · exact exists_2882 h0
  · exact exists_2883 h0
  · exact exists_2884 h0
  · exact exists_2885 h0
  · exact exists_2886 h0
  · exact exists_2887 h0
  · exact exists_2888 h0
  · exact exists_2889 h0
  · exact exists_2890 h0
  · exact exists_2891 h0
  · exact exists_2892 h0
  · exact exists_2893 h0
  · exact exists_2894 h0
  · exact exists_2895 h0
  · exact exists_2896 h0
  · exact exists_2897 h0
  · exact exists_2898 h0
  · exact exists_2899 h0
  · exact exists_2900 h0
  · exact exists_2901 h0

private theorem of_range (n : ℕ) (hlo : 2752 ≤ n) (hN : n ≤ 2901) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  rcases Nat.lt_or_ge n 2777 with h2777 | h2777
  · exact block_2752_2776 n hlo (Nat.lt_succ_iff.mp h2777) h0
  rcases Nat.lt_or_ge n 2802 with h2802 | h2802
  · exact block_2777_2801 n h2777 (Nat.lt_succ_iff.mp h2802) h0
  rcases Nat.lt_or_ge n 2827 with h2827 | h2827
  · exact block_2802_2826 n h2802 (Nat.lt_succ_iff.mp h2827) h0
  rcases Nat.lt_or_ge n 2852 with h2852 | h2852
  · exact block_2827_2851 n h2827 (Nat.lt_succ_iff.mp h2852) h0
  rcases Nat.lt_or_ge n 2877 with h2877 | h2877
  · exact block_2852_2876 n h2852 (Nat.lt_succ_iff.mp h2877) h0
  exact block_2877_2901 n h2877 hN h0

def H1 : Prop := ∀ n : ℕ, 2751 < n → n ≤ 2901 → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop := ∀ n : ℕ, 2901 < n → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2752 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2901
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154723_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
