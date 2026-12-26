import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (h0 : 0 < 801) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 801 :=
  ⟨0, 0, 4, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (h0 : 0 < 802) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 802 :=
  ⟨0, 0, 15, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (h0 : 0 < 803) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 803 :=
  ⟨0, 0, 19, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (h0 : 0 < 804) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 804 :=
  ⟨0, 1, 19, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (h0 : 0 < 805) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 805 :=
  ⟨0, 2, 4, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (h0 : 0 < 806) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 806 :=
  ⟨0, 2, 15, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (h0 : 0 < 807) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 807 :=
  ⟨0, 2, 19, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (h0 : 0 < 808) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 808 :=
  ⟨1, 1, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (h0 : 0 < 809) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 809 :=
  ⟨0, 0, 18, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (h0 : 0 < 810) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 810 :=
  ⟨0, 0, 5, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (h0 : 0 < 811) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 811 :=
  ⟨0, 0, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (h0 : 0 < 812) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 812 :=
  ⟨0, 1, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (h0 : 0 < 813) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 813 :=
  ⟨0, 2, 18, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (h0 : 0 < 814) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 814 :=
  ⟨0, 2, 5, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (h0 : 0 < 815) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 815 :=
  ⟨0, 2, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (h0 : 0 < 816) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 816 :=
  ⟨1, 1, 9, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (h0 : 0 < 817) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 817 :=
  ⟨0, 4, 4, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (h0 : 0 < 818) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 818 :=
  ⟨0, 3, 18, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (h0 : 0 < 819) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 819 :=
  ⟨0, 0, 17, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (h0 : 0 < 820) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 820 :=
  ⟨0, 1, 17, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (h0 : 0 < 821) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 821 :=
  ⟨0, 0, 6, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (h0 : 0 < 822) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 822 :=
  ⟨0, 0, 14, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (h0 : 0 < 823) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 823 :=
  ⟨0, 1, 14, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (h0 : 0 < 824) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 824 :=
  ⟨1, 0, 3, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (h0 : 0 < 825) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 825 :=
  ⟨0, 2, 6, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (h0 : 0 < 826) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 826 :=
  ⟨0, 2, 14, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (h0 : 0 < 827) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 827 :=
  ⟨0, 4, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (h0 : 0 < 828) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 828 :=
  ⟨0, 3, 17, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (h0 : 0 < 829) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 829 :=
  ⟨1, 1, 7, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (h0 : 0 < 830) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 830 :=
  ⟨0, 0, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (h0 : 0 < 831) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 831 :=
  ⟨0, 1, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (h0 : 0 < 832) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 832 :=
  ⟨2, 1, 1, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (h0 : 0 < 833) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 833 :=
  ⟨0, 0, 16, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (h0 : 0 < 834) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 834 :=
  ⟨0, 0, 7, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (h0 : 0 < 835) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 835 :=
  ⟨0, 1, 7, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (h0 : 0 < 836) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 836 :=
  ⟨0, 5, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (h0 : 0 < 837) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 837 :=
  ⟨0, 2, 16, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (h0 : 0 < 838) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 838 :=
  ⟨0, 2, 7, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (h0 : 0 < 839) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 839 :=
  ⟨0, 3, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (h0 : 0 < 840) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 840 :=
  ⟨1, 1, 8, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (h0 : 0 < 841) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 841 :=
  ⟨0, 8, 10, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (h0 : 0 < 842) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 842 :=
  ⟨0, 0, 0, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (h0 : 0 < 843) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 843 :=
  ⟨0, 0, 1, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (h0 : 0 < 844) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 844 :=
  ⟨0, 1, 1, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (h0 : 0 < 845) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 845 :=
  ⟨0, 6, 18, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (h0 : 0 < 846) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 846 :=
  ⟨0, 0, 2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (h0 : 0 < 847) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 847 :=
  ⟨0, 1, 2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (h0 : 0 < 848) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 848 :=
  ⟨1, 3, 9, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (h0 : 0 < 849) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 849 :=
  ⟨0, 0, 8, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (h0 : 0 < 850) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 850 :=
  ⟨0, 1, 8, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (h0 : 0 < 851) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 851 :=
  ⟨0, 0, 3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (h0 : 0 < 852) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 852 :=
  ⟨0, 1, 3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (h0 : 0 < 853) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 853 :=
  ⟨0, 2, 8, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (h0 : 0 < 854) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 854 :=
  ⟨0, 0, 18, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (h0 : 0 < 855) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 855 :=
  ⟨0, 1, 18, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (h0 : 0 < 856) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 856 :=
  ⟨1, 1, 4, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (h0 : 0 < 857) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 857 :=
  ⟨0, 6, 6, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (h0 : 0 < 858) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 858 :=
  ⟨0, 0, 4, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (h0 : 0 < 859) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 859 :=
  ⟨0, 1, 4, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (h0 : 0 < 860) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 860 :=
  ⟨0, 3, 3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (h0 : 0 < 861) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 861 :=
  ⟨1, 0, 2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (h0 : 0 < 862) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 862 :=
  ⟨0, 2, 4, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (h0 : 0 < 863) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 863 :=
  ⟨0, 3, 18, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (h0 : 0 < 864) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 864 :=
  ⟨2, 0, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (h0 : 0 < 865) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 865 :=
  ⟨0, 4, 8, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (h0 : 0 < 866) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 866 :=
  ⟨0, 0, 9, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (h0 : 0 < 867) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 867 :=
  ⟨0, 0, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (h0 : 0 < 868) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 868 :=
  ⟨0, 1, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (h0 : 0 < 869) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 869 :=
  ⟨0, 6, 16, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (h0 : 0 < 870) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 870 :=
  ⟨0, 2, 9, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (h0 : 0 < 871) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 871 :=
  ⟨0, 2, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (h0 : 0 < 872) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 872 :=
  ⟨1, 3, 8, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (h0 : 0 < 873) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 873 :=
  ⟨0, 0, 14, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (h0 : 0 < 874) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 874 :=
  ⟨0, 0, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (h0 : 0 < 875) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 875 :=
  ⟨0, 1, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (h0 : 0 < 876) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 876 :=
  ⟨0, 3, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (h0 : 0 < 877) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 877 :=
  ⟨0, 2, 14, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (h0 : 0 < 878) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 878 :=
  ⟨0, 0, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (h0 : 0 < 879) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 879 :=
  ⟨0, 1, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (h0 : 0 < 880) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 880 :=
  ⟨1, 1, 7, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (h0 : 0 < 881) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 881 :=
  ⟨1, 0, 3, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (h0 : 0 < 882) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 882 :=
  ⟨0, 0, 16, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (h0 : 0 < 883) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 883 :=
  ⟨0, 0, 21, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (h0 : 0 < 884) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 884 :=
  ⟨0, 1, 21, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (h0 : 0 < 885) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 885 :=
  ⟨0, 0, 10, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (h0 : 0 < 886) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 886 :=
  ⟨0, 1, 10, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (h0 : 0 < 887) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 887 :=
  ⟨0, 2, 21, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (h0 : 0 < 888) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 888 :=
  ⟨1, 0, 5, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (h0 : 0 < 889) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 889 :=
  ⟨0, 2, 10, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (h0 : 0 < 890) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 890 :=
  ⟨0, 4, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (h0 : 0 < 891) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 891 :=
  ⟨0, 0, 7, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (h0 : 0 < 892) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 892 :=
  ⟨0, 1, 7, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (h0 : 0 < 893) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 893 :=
  ⟨1, 2, 6, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (h0 : 0 < 894) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 894 :=
  ⟨0, 3, 10, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (h0 : 0 < 895) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 895 :=
  ⟨0, 2, 7, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (h0 : 0 < 896) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 896 :=
  ⟨3, 0, 2, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (h0 : 0 < 897) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 897 :=
  ⟨0, 8, 16, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (h0 : 0 < 898) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 898 :=
  ⟨0, 4, 16, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (h0 : 0 < 899) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 899 :=
  ⟨0, 0, 13, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (h0 : 0 < 900) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 900 :=
  ⟨0, 1, 13, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (h0 : 0 < 901) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 901 :=
  ⟨0, 0, 0, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (h0 : 0 < 902) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 902 :=
  ⟨0, 0, 1, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (h0 : 0 < 903) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 903 :=
  ⟨0, 1, 1, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (h0 : 0 < 904) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 904 :=
  ⟨1, 0, 0, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (h0 : 0 < 905) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 905 :=
  ⟨0, 0, 2, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (h0 : 0 < 906) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 906 :=
  ⟨0, 0, 8, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (h0 : 0 < 907) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 907 :=
  ⟨0, 1, 8, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (h0 : 0 < 908) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 908 :=
  ⟨0, 3, 13, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (h0 : 0 < 909) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 909 :=
  ⟨0, 2, 2, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (h0 : 0 < 910) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 910 :=
  ⟨0, 0, 3, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (h0 : 0 < 911) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 911 :=
  ⟨0, 1, 3, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (h0 : 0 < 912) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 912 :=
  ⟨1, 1, 1, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (h0 : 0 < 913) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 913 :=
  ⟨0, 8, 8, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (h0 : 0 < 914) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 914 :=
  ⟨0, 2, 3, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (h0 : 0 < 915) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 915 :=
  ⟨0, 0, 17, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (h0 : 0 < 916) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 916 :=
  ⟨0, 1, 17, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (h0 : 0 < 917) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 917 :=
  ⟨0, 0, 4, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (h0 : 0 < 918) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 918 :=
  ⟨0, 1, 4, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (h0 : 0 < 919) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 919 :=
  ⟨0, 2, 17, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (h0 : 0 < 920) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 920 :=
  ⟨1, 0, 2, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (h0 : 0 < 921) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 921 :=
  ⟨0, 2, 4, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (h0 : 0 < 922) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 922 :=
  ⟨0, 4, 8, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (h0 : 0 < 923) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 923 :=
  ⟨0, 0, 9, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (h0 : 0 < 924) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 924 :=
  ⟨0, 1, 9, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (h0 : 0 < 925) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 925 :=
  ⟨1, 2, 4, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (h0 : 0 < 926) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 926 :=
  ⟨0, 0, 5, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (h0 : 0 < 927) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 927 :=
  ⟨0, 1, 5, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (h0 : 0 < 928) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 928 :=
  ⟨2, 2, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (h0 : 0 < 929) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 929 :=
  ⟨0, 0, 12, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (h0 : 0 < 930) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 930 :=
  ⟨0, 0, 20, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (h0 : 0 < 931) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 931 :=
  ⟨0, 1, 20, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (h0 : 0 < 932) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 932 :=
  ⟨0, 3, 9, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (h0 : 0 < 933) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 933 :=
  ⟨0, 0, 16, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (h0 : 0 < 934) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 934 :=
  ⟨0, 1, 16, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (h0 : 0 < 935) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 935 :=
  ⟨0, 3, 5, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (h0 : 0 < 936) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 936 :=
  ⟨1, 0, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (h0 : 0 < 937) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 937 :=
  ⟨0, 0, 6, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (h0 : 0 < 938) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 938 :=
  ⟨0, 0, 19, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (h0 : 0 < 939) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 939 :=
  ⟨0, 1, 19, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (h0 : 0 < 940) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 940 :=
  ⟨0, 5, 17, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (h0 : 0 < 941) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 941 :=
  ⟨0, 2, 6, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (h0 : 0 < 942) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 942 :=
  ⟨0, 0, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (h0 : 0 < 943) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 943 :=
  ⟨0, 1, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (h0 : 0 < 944) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 944 :=
  ⟨1, 1, 3, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (h0 : 0 < 945) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 945 :=
  ⟨0, 4, 12, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (h0 : 0 < 946) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 946 :=
  ⟨0, 2, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (h0 : 0 < 947) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 947 :=
  ⟨0, 3, 19, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (h0 : 0 < 948) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 948 :=
  ⟨0, 5, 9, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (h0 : 0 < 949) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 949 :=
  ⟨0, 4, 16, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (h0 : 0 < 950) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 950 :=
  ⟨0, 0, 7, 30, by norm_num, by norm_num, by norm_num⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 950 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
