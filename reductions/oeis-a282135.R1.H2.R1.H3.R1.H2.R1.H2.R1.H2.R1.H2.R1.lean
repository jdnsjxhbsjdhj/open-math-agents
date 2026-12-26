import OMAReductions.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 at k = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (h1 : ¬ (3 * 801 + 2).Prime) (h2 : ¬ (6 * 801 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 801 :=
  ⟨1, 799, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (h1 : ¬ (3 * 802 + 2).Prime) (h2 : ¬ (6 * 802 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 802 :=
  absurd (by norm_num) h2
private theorem exists_803 (h1 : ¬ (3 * 803 + 2).Prime) (h2 : ¬ (6 * 803 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 803 :=
  absurd (by norm_num) h1
private theorem exists_804 (h1 : ¬ (3 * 804 + 2).Prime) (h2 : ¬ (6 * 804 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 804 :=
  ⟨1, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (h1 : ¬ (3 * 805 + 2).Prime) (h2 : ¬ (6 * 805 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 805 :=
  absurd (by norm_num) h1
private theorem exists_806 (h1 : ¬ (3 * 806 + 2).Prime) (h2 : ¬ (6 * 806 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 806 :=
  ⟨3, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (h1 : ¬ (3 * 807 + 2).Prime) (h2 : ¬ (6 * 807 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 807 :=
  absurd (by norm_num) h1
private theorem exists_808 (h1 : ¬ (3 * 808 + 2).Prime) (h2 : ¬ (6 * 808 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 808 :=
  ⟨8, 799, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (h1 : ¬ (3 * 809 + 2).Prime) (h2 : ¬ (6 * 809 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 809 :=
  ⟨6, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (h1 : ¬ (3 * 810 + 2).Prime) (h2 : ¬ (6 * 810 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 810 :=
  absurd (by norm_num) h2
private theorem exists_811 (h1 : ¬ (3 * 811 + 2).Prime) (h2 : ¬ (6 * 811 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 811 :=
  ⟨8, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (h1 : ¬ (3 * 812 + 2).Prime) (h2 : ¬ (6 * 812 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 812 :=
  ⟨0, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (h1 : ¬ (3 * 813 + 2).Prime) (h2 : ¬ (6 * 813 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 813 :=
  absurd (by norm_num) h1
private theorem exists_814 (h1 : ¬ (3 * 814 + 2).Prime) (h2 : ¬ (6 * 814 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 814 :=
  ⟨1, 812, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (h1 : ¬ (3 * 815 + 2).Prime) (h2 : ¬ (6 * 815 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 815 :=
  absurd (by norm_num) h1
private theorem exists_816 (h1 : ¬ (3 * 816 + 2).Prime) (h2 : ¬ (6 * 816 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 816 :=
  ⟨1, 814, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (h1 : ¬ (3 * 817 + 2).Prime) (h2 : ¬ (6 * 817 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 817 :=
  absurd (by norm_num) h2
private theorem exists_818 (h1 : ¬ (3 * 818 + 2).Prime) (h2 : ¬ (6 * 818 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 818 :=
  absurd (by norm_num) h2
private theorem exists_819 (h1 : ¬ (3 * 819 + 2).Prime) (h2 : ¬ (6 * 819 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 819 :=
  absurd (by norm_num) h1
private theorem exists_820 (h1 : ¬ (3 * 820 + 2).Prime) (h2 : ¬ (6 * 820 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 820 :=
  ⟨0, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (h1 : ¬ (3 * 821 + 2).Prime) (h2 : ¬ (6 * 821 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 821 :=
  ⟨1, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (h1 : ¬ (3 * 822 + 2).Prime) (h2 : ¬ (6 * 822 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 822 :=
  absurd (by norm_num) h2
private theorem exists_823 (h1 : ¬ (3 * 823 + 2).Prime) (h2 : ¬ (6 * 823 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 823 :=
  ⟨0, 822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (h1 : ¬ (3 * 824 + 2).Prime) (h2 : ¬ (6 * 824 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 824 :=
  ⟨0, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (h1 : ¬ (3 * 825 + 2).Prime) (h2 : ¬ (6 * 825 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 825 :=
  absurd (by norm_num) h1
private theorem exists_826 (h1 : ¬ (3 * 826 + 2).Prime) (h2 : ¬ (6 * 826 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 826 :=
  absurd (by norm_num) h2
private theorem exists_827 (h1 : ¬ (3 * 827 + 2).Prime) (h2 : ¬ (6 * 827 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 827 :=
  ⟨3, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (h1 : ¬ (3 * 828 + 2).Prime) (h2 : ¬ (6 * 828 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 828 :=
  absurd (by norm_num) h2
private theorem exists_829 (h1 : ¬ (3 * 829 + 2).Prime) (h2 : ¬ (6 * 829 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 829 :=
  ⟨0, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (h1 : ¬ (3 * 830 + 2).Prime) (h2 : ¬ (6 * 830 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 830 :=
  ⟨1, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (h1 : ¬ (3 * 831 + 2).Prime) (h2 : ¬ (6 * 831 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 831 :=
  absurd (by norm_num) h2
private theorem exists_832 (h1 : ¬ (3 * 832 + 2).Prime) (h2 : ¬ (6 * 832 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 832 :=
  absurd (by norm_num) h2
private theorem exists_833 (h1 : ¬ (3 * 833 + 2).Prime) (h2 : ¬ (6 * 833 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 833 :=
  absurd (by norm_num) h2
private theorem exists_834 (h1 : ¬ (3 * 834 + 2).Prime) (h2 : ¬ (6 * 834 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 834 :=
  ⟨0, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (h1 : ¬ (3 * 835 + 2).Prime) (h2 : ¬ (6 * 835 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 835 :=
  absurd (by norm_num) h2
private theorem exists_836 (h1 : ¬ (3 * 836 + 2).Prime) (h2 : ¬ (6 * 836 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 836 :=
  ⟨1, 834, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (h1 : ¬ (3 * 837 + 2).Prime) (h2 : ¬ (6 * 837 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 837 :=
  absurd (by norm_num) h2
private theorem exists_838 (h1 : ¬ (3 * 838 + 2).Prime) (h2 : ¬ (6 * 838 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 838 :=
  ⟨1, 836, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (h1 : ¬ (3 * 839 + 2).Prime) (h2 : ¬ (6 * 839 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 839 :=
  ⟨2, 836, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (h1 : ¬ (3 * 840 + 2).Prime) (h2 : ¬ (6 * 840 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 840 :=
  ⟨0, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (h1 : ¬ (3 * 841 + 2).Prime) (h2 : ¬ (6 * 841 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 841 :=
  ⟨1, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (h1 : ¬ (3 * 842 + 2).Prime) (h2 : ¬ (6 * 842 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 842 :=
  ⟨0, 841, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (h1 : ¬ (3 * 843 + 2).Prime) (h2 : ¬ (6 * 843 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 843 :=
  absurd (by norm_num) h1
private theorem exists_844 (h1 : ¬ (3 * 844 + 2).Prime) (h2 : ¬ (6 * 844 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 844 :=
  ⟨2, 841, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (h1 : ¬ (3 * 845 + 2).Prime) (h2 : ¬ (6 * 845 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 845 :=
  ⟨3, 841, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (h1 : ¬ (3 * 846 + 2).Prime) (h2 : ¬ (6 * 846 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 846 :=
  absurd (by norm_num) h2
private theorem exists_847 (h1 : ¬ (3 * 847 + 2).Prime) (h2 : ¬ (6 * 847 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 847 :=
  absurd (by norm_num) h1
private theorem exists_848 (h1 : ¬ (3 * 848 + 2).Prime) (h2 : ¬ (6 * 848 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 848 :=
  ⟨0, 847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (h1 : ¬ (3 * 849 + 2).Prime) (h2 : ¬ (6 * 849 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 849 :=
  absurd (by norm_num) h1
private theorem exists_850 (h1 : ¬ (3 * 850 + 2).Prime) (h2 : ¬ (6 * 850 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 850 :=
  absurd (by norm_num) h2
private theorem exists_851 (h1 : ¬ (3 * 851 + 2).Prime) (h2 : ¬ (6 * 851 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 851 :=
  absurd (by norm_num) h2
private theorem exists_852 (h1 : ¬ (3 * 852 + 2).Prime) (h2 : ¬ (6 * 852 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 852 :=
  absurd (by norm_num) h2
private theorem exists_853 (h1 : ¬ (3 * 853 + 2).Prime) (h2 : ¬ (6 * 853 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 853 :=
  absurd (by norm_num) h2
private theorem exists_854 (h1 : ¬ (3 * 854 + 2).Prime) (h2 : ¬ (6 * 854 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 854 :=
  ⟨4, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (h1 : ¬ (3 * 855 + 2).Prime) (h2 : ¬ (6 * 855 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 855 :=
  ⟨7, 847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (h1 : ¬ (3 * 856 + 2).Prime) (h2 : ¬ (6 * 856 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 856 :=
  ⟨6, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (h1 : ¬ (3 * 857 + 2).Prime) (h2 : ¬ (6 * 857 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 857 :=
  ⟨7, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (h1 : ¬ (3 * 858 + 2).Prime) (h2 : ¬ (6 * 858 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 858 :=
  ⟨0, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (h1 : ¬ (3 * 859 + 2).Prime) (h2 : ¬ (6 * 859 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 859 :=
  absurd (by norm_num) h1
private theorem exists_860 (h1 : ¬ (3 * 860 + 2).Prime) (h2 : ¬ (6 * 860 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 860 :=
  ⟨1, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (h1 : ¬ (3 * 861 + 2).Prime) (h2 : ¬ (6 * 861 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 861 :=
  absurd (by norm_num) h2
private theorem exists_862 (h1 : ¬ (3 * 862 + 2).Prime) (h2 : ¬ (6 * 862 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 862 :=
  ⟨0, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (h1 : ¬ (3 * 863 + 2).Prime) (h2 : ¬ (6 * 863 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 863 :=
  absurd (by norm_num) h1
private theorem exists_864 (h1 : ¬ (3 * 864 + 2).Prime) (h2 : ¬ (6 * 864 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 864 :=
  ⟨2, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (h1 : ¬ (3 * 865 + 2).Prime) (h2 : ¬ (6 * 865 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 865 :=
  ⟨0, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (h1 : ¬ (3 * 866 + 2).Prime) (h2 : ¬ (6 * 866 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 866 :=
  absurd (by norm_num) h2
private theorem exists_867 (h1 : ¬ (3 * 867 + 2).Prime) (h2 : ¬ (6 * 867 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 867 :=
  ⟨2, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (h1 : ¬ (3 * 868 + 2).Prime) (h2 : ¬ (6 * 868 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 868 :=
  absurd (by norm_num) h2
private theorem exists_869 (h1 : ¬ (3 * 869 + 2).Prime) (h2 : ¬ (6 * 869 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 869 :=
  absurd (by norm_num) h1
private theorem exists_870 (h1 : ¬ (3 * 870 + 2).Prime) (h2 : ¬ (6 * 870 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 870 :=
  ⟨8, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (h1 : ¬ (3 * 871 + 2).Prime) (h2 : ¬ (6 * 871 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 871 :=
  absurd (by norm_num) h2
private theorem exists_872 (h1 : ¬ (3 * 872 + 2).Prime) (h2 : ¬ (6 * 872 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 872 :=
  absurd (by norm_num) h2
private theorem exists_873 (h1 : ¬ (3 * 873 + 2).Prime) (h2 : ¬ (6 * 873 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 873 :=
  absurd (by norm_num) h1
private theorem exists_874 (h1 : ¬ (3 * 874 + 2).Prime) (h2 : ¬ (6 * 874 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 874 :=
  ⟨1, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (h1 : ¬ (3 * 875 + 2).Prime) (h2 : ¬ (6 * 875 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 875 :=
  ⟨2, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (h1 : ¬ (3 * 876 + 2).Prime) (h2 : ¬ (6 * 876 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 876 :=
  ⟨3, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (h1 : ¬ (3 * 877 + 2).Prime) (h2 : ¬ (6 * 877 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 877 :=
  absurd (by norm_num) h1
private theorem exists_878 (h1 : ¬ (3 * 878 + 2).Prime) (h2 : ¬ (6 * 878 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 878 :=
  ⟨1, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (h1 : ¬ (3 * 879 + 2).Prime) (h2 : ¬ (6 * 879 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 879 :=
  ⟨0, 878, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (h1 : ¬ (3 * 880 + 2).Prime) (h2 : ¬ (6 * 880 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 880 :=
  absurd (by norm_num) h2
private theorem exists_881 (h1 : ¬ (3 * 881 + 2).Prime) (h2 : ¬ (6 * 881 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 881 :=
  ⟨1, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (h1 : ¬ (3 * 882 + 2).Prime) (h2 : ¬ (6 * 882 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 882 :=
  ⟨2, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (h1 : ¬ (3 * 883 + 2).Prime) (h2 : ¬ (6 * 883 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 883 :=
  ⟨0, 882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (h1 : ¬ (3 * 884 + 2).Prime) (h2 : ¬ (6 * 884 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 884 :=
  ⟨0, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (h1 : ¬ (3 * 885 + 2).Prime) (h2 : ¬ (6 * 885 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 885 :=
  absurd (by norm_num) h1
private theorem exists_886 (h1 : ¬ (3 * 886 + 2).Prime) (h2 : ¬ (6 * 886 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 886 :=
  ⟨1, 884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (h1 : ¬ (3 * 887 + 2).Prime) (h2 : ¬ (6 * 887 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 887 :=
  absurd (by norm_num) h1
private theorem exists_888 (h1 : ¬ (3 * 888 + 2).Prime) (h2 : ¬ (6 * 888 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 888 :=
  ⟨3, 884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (h1 : ¬ (3 * 889 + 2).Prime) (h2 : ¬ (6 * 889 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 889 :=
  ⟨0, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (h1 : ¬ (3 * 890 + 2).Prime) (h2 : ¬ (6 * 890 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 890 :=
  ⟨1, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (h1 : ¬ (3 * 891 + 2).Prime) (h2 : ¬ (6 * 891 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 891 :=
  absurd (by norm_num) h2
private theorem exists_892 (h1 : ¬ (3 * 892 + 2).Prime) (h2 : ¬ (6 * 892 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 892 :=
  ⟨0, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (h1 : ¬ (3 * 893 + 2).Prime) (h2 : ¬ (6 * 893 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 893 :=
  ⟨1, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (h1 : ¬ (3 * 894 + 2).Prime) (h2 : ¬ (6 * 894 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 894 :=
  ⟨2, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (h1 : ¬ (3 * 895 + 2).Prime) (h2 : ¬ (6 * 895 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 895 :=
  absurd (by norm_num) h1
private theorem exists_896 (h1 : ¬ (3 * 896 + 2).Prime) (h2 : ¬ (6 * 896 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 896 :=
  ⟨4, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (h1 : ¬ (3 * 897 + 2).Prime) (h2 : ¬ (6 * 897 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 897 :=
  absurd (by norm_num) h1
private theorem exists_898 (h1 : ¬ (3 * 898 + 2).Prime) (h2 : ¬ (6 * 898 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 898 :=
  ⟨0, 897, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (h1 : ¬ (3 * 899 + 2).Prime) (h2 : ¬ (6 * 899 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 899 :=
  absurd (by norm_num) h1
private theorem exists_900 (h1 : ¬ (3 * 900 + 2).Prime) (h2 : ¬ (6 * 900 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 900 :=
  ⟨0, 899, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (h1 : ¬ (3 * 901 + 2).Prime) (h2 : ¬ (6 * 901 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 901 :=
  absurd (by norm_num) h2
private theorem exists_902 (h1 : ¬ (3 * 902 + 2).Prime) (h2 : ¬ (6 * 902 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 902 :=
  absurd (by norm_num) h2
private theorem exists_903 (h1 : ¬ (3 * 903 + 2).Prime) (h2 : ¬ (6 * 903 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 903 :=
  absurd (by norm_num) h1
private theorem exists_904 (h1 : ¬ (3 * 904 + 2).Prime) (h2 : ¬ (6 * 904 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 904 :=
  ⟨1, 902, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (h1 : ¬ (3 * 905 + 2).Prime) (h2 : ¬ (6 * 905 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 905 :=
  absurd (by norm_num) h2
private theorem exists_906 (h1 : ¬ (3 * 906 + 2).Prime) (h2 : ¬ (6 * 906 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 906 :=
  absurd (by norm_num) h2
private theorem exists_907 (h1 : ¬ (3 * 907 + 2).Prime) (h2 : ¬ (6 * 907 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 907 :=
  absurd (by norm_num) h2
private theorem exists_908 (h1 : ¬ (3 * 908 + 2).Prime) (h2 : ¬ (6 * 908 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 908 :=
  absurd (by norm_num) h2
private theorem exists_909 (h1 : ¬ (3 * 909 + 2).Prime) (h2 : ¬ (6 * 909 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 909 :=
  absurd (by norm_num) h1
private theorem exists_910 (h1 : ¬ (3 * 910 + 2).Prime) (h2 : ¬ (6 * 910 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 910 :=
  ⟨3, 906, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (h1 : ¬ (3 * 911 + 2).Prime) (h2 : ¬ (6 * 911 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 911 :=
  ⟨4, 906, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (h1 : ¬ (3 * 912 + 2).Prime) (h2 : ¬ (6 * 912 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 912 :=
  ⟨0, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (h1 : ¬ (3 * 913 + 2).Prime) (h2 : ¬ (6 * 913 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 913 :=
  absurd (by norm_num) h1
private theorem exists_914 (h1 : ¬ (3 * 914 + 2).Prime) (h2 : ¬ (6 * 914 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 914 :=
  ⟨0, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (h1 : ¬ (3 * 915 + 2).Prime) (h2 : ¬ (6 * 915 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 915 :=
  ⟨1, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (h1 : ¬ (3 * 916 + 2).Prime) (h2 : ¬ (6 * 916 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 916 :=
  ⟨2, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (h1 : ¬ (3 * 917 + 2).Prime) (h2 : ¬ (6 * 917 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 917 :=
  absurd (by norm_num) h1
private theorem exists_918 (h1 : ¬ (3 * 918 + 2).Prime) (h2 : ¬ (6 * 918 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 918 :=
  ⟨0, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (h1 : ¬ (3 * 919 + 2).Prime) (h2 : ¬ (6 * 919 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 919 :=
  ⟨1, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (h1 : ¬ (3 * 920 + 2).Prime) (h2 : ¬ (6 * 920 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 920 :=
  absurd (by norm_num) h2
private theorem exists_921 (h1 : ¬ (3 * 921 + 2).Prime) (h2 : ¬ (6 * 921 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 921 :=
  absurd (by norm_num) h2
private theorem exists_922 (h1 : ¬ (3 * 922 + 2).Prime) (h2 : ¬ (6 * 922 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 922 :=
  ⟨0, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (h1 : ¬ (3 * 923 + 2).Prime) (h2 : ¬ (6 * 923 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 923 :=
  ⟨1, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (h1 : ¬ (3 * 924 + 2).Prime) (h2 : ¬ (6 * 924 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 924 :=
  ⟨2, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (h1 : ¬ (3 * 925 + 2).Prime) (h2 : ¬ (6 * 925 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 925 :=
  absurd (by norm_num) h1
private theorem exists_926 (h1 : ¬ (3 * 926 + 2).Prime) (h2 : ¬ (6 * 926 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 926 :=
  absurd (by norm_num) h2
private theorem exists_927 (h1 : ¬ (3 * 927 + 2).Prime) (h2 : ¬ (6 * 927 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 927 :=
  absurd (by norm_num) h2
private theorem exists_928 (h1 : ¬ (3 * 928 + 2).Prime) (h2 : ¬ (6 * 928 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 928 :=
  absurd (by norm_num) h2
private theorem exists_929 (h1 : ¬ (3 * 929 + 2).Prime) (h2 : ¬ (6 * 929 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 929 :=
  absurd (by norm_num) h1
private theorem exists_930 (h1 : ¬ (3 * 930 + 2).Prime) (h2 : ¬ (6 * 930 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 930 :=
  absurd (by norm_num) h2
private theorem exists_931 (h1 : ¬ (3 * 931 + 2).Prime) (h2 : ¬ (6 * 931 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 931 :=
  ⟨2, 928, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (h1 : ¬ (3 * 932 + 2).Prime) (h2 : ¬ (6 * 932 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 932 :=
  ⟨0, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (h1 : ¬ (3 * 933 + 2).Prime) (h2 : ¬ (6 * 933 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 933 :=
  absurd (by norm_num) h1
private theorem exists_934 (h1 : ¬ (3 * 934 + 2).Prime) (h2 : ¬ (6 * 934 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 934 :=
  ⟨2, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (h1 : ¬ (3 * 935 + 2).Prime) (h2 : ¬ (6 * 935 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 935 :=
  ⟨3, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (h1 : ¬ (3 * 936 + 2).Prime) (h2 : ¬ (6 * 936 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 936 :=
  ⟨4, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (h1 : ¬ (3 * 937 + 2).Prime) (h2 : ¬ (6 * 937 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 937 :=
  absurd (by norm_num) h2
private theorem exists_938 (h1 : ¬ (3 * 938 + 2).Prime) (h2 : ¬ (6 * 938 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 938 :=
  ⟨6, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (h1 : ¬ (3 * 939 + 2).Prime) (h2 : ¬ (6 * 939 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 939 :=
  absurd (by norm_num) h1
private theorem exists_940 (h1 : ¬ (3 * 940 + 2).Prime) (h2 : ¬ (6 * 940 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 940 :=
  absurd (by norm_num) h2
private theorem exists_941 (h1 : ¬ (3 * 941 + 2).Prime) (h2 : ¬ (6 * 941 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 941 :=
  absurd (by norm_num) h2
private theorem exists_942 (h1 : ¬ (3 * 942 + 2).Prime) (h2 : ¬ (6 * 942 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 942 :=
  absurd (by norm_num) h2
private theorem exists_943 (h1 : ¬ (3 * 943 + 2).Prime) (h2 : ¬ (6 * 943 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 943 :=
  absurd (by norm_num) h2
private theorem exists_944 (h1 : ¬ (3 * 944 + 2).Prime) (h2 : ¬ (6 * 944 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 944 :=
  ⟨1, 942, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (h1 : ¬ (3 * 945 + 2).Prime) (h2 : ¬ (6 * 945 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 945 :=
  absurd (by norm_num) h1
private theorem exists_946 (h1 : ¬ (3 * 946 + 2).Prime) (h2 : ¬ (6 * 946 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 946 :=
  ⟨1, 944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (h1 : ¬ (3 * 947 + 2).Prime) (h2 : ¬ (6 * 947 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 947 :=
  absurd (by norm_num) h1
private theorem exists_948 (h1 : ¬ (3 * 948 + 2).Prime) (h2 : ¬ (6 * 948 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 948 :=
  absurd (by norm_num) h2
private theorem exists_949 (h1 : ¬ (3 * 949 + 2).Prime) (h2 : ¬ (6 * 949 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 949 :=
  ⟨0, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (h1 : ¬ (3 * 950 + 2).Prime) (h2 : ¬ (6 * 950 + 1).Prime) : ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = 950 :=
  absurd (by norm_num) h2

private theorem block_801_825 (k : ℕ) (hlo : 801 ≤ k) (hhi : k ≤ 825) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (k : ℕ) (hlo : 826 ≤ k) (hhi : k ≤ 850) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (k : ℕ) (hlo : 851 ≤ k) (hhi : k ≤ 875) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (k : ℕ) (hlo : 876 ≤ k) (hhi : k ≤ 900) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1
private theorem block_901_925 (k : ℕ) (hlo : 901 ≤ k) (hhi : k ≤ 925) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (k : ℕ) (hlo : 926 ≤ k) (hhi : k ≤ 950) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1

private theorem of_range (k : ℕ) (hlo : 801 ≤ k) (hN : k ≤ 950) (h0 : ¬ (3 * k + 2).Prime) (h1 : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 826 with h826 | h826
  · exact block_801_825 k hlo (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge k 851 with h851 | h851
  · exact block_826_850 k h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge k 876 with h876 | h876
  · exact block_851_875 k h851 (Nat.lt_succ_iff.mp h876) h0 h1
  rcases Nat.lt_or_ge k 901 with h901 | h901
  · exact block_876_900 k h876 (Nat.lt_succ_iff.mp h901) h0 h1
  rcases Nat.lt_or_ge k 926 with h926 | h926
  · exact block_901_925 k h901 (Nat.lt_succ_iff.mp h926) h0 h1
  exact block_926_950 k h926 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 800 < k → k ≤ 950 → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 950 < k → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 801 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 950
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
