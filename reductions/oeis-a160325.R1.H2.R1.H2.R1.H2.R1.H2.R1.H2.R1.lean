import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 801 :=
  ⟨0, 9, 18, by norm_num⟩
private theorem exists_802 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 802 :=
  ⟨1, 9, 18, by norm_num⟩
private theorem exists_803 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 803 :=
  ⟨4, 13, 9, by norm_num⟩
private theorem exists_804 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 804 :=
  ⟨2, 9, 18, by norm_num⟩
private theorem exists_805 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 805 :=
  ⟨4, 6, 21, by norm_num⟩
private theorem exists_806 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 806 :=
  ⟨0, 14, 4, by norm_num⟩
private theorem exists_807 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 807 :=
  ⟨1, 14, 4, by norm_num⟩
private theorem exists_808 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 808 :=
  ⟨4, 2, 23, by norm_num⟩
private theorem exists_809 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 809 :=
  ⟨2, 14, 4, by norm_num⟩
private theorem exists_810 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 810 :=
  ⟨5, 6, 21, by norm_num⟩
private theorem exists_811 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 811 :=
  ⟨4, 9, 18, by norm_num⟩
private theorem exists_812 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 812 :=
  ⟨3, 14, 4, by norm_num⟩
private theorem exists_813 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 813 :=
  ⟨5, 2, 23, by norm_num⟩
private theorem exists_814 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 814 :=
  ⟨0, 11, 15, by norm_num⟩
private theorem exists_815 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 815 :=
  ⟨0, 5, 22, by norm_num⟩
private theorem exists_816 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 816 :=
  ⟨1, 5, 22, by norm_num⟩
private theorem exists_817 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 817 :=
  ⟨2, 11, 15, by norm_num⟩
private theorem exists_818 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 818 :=
  ⟨0, 3, 23, by norm_num⟩
private theorem exists_819 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 819 :=
  ⟨0, 14, 5, by norm_num⟩
private theorem exists_820 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 820 :=
  ⟨1, 14, 5, by norm_num⟩
private theorem exists_821 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 821 :=
  ⟨0, 13, 10, by norm_num⟩
private theorem exists_822 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 822 :=
  ⟨1, 13, 10, by norm_num⟩
private theorem exists_823 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 823 :=
  ⟨0, 12, 13, by norm_num⟩
private theorem exists_824 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 824 :=
  ⟨1, 12, 13, by norm_num⟩
private theorem exists_825 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 825 :=
  ⟨0, 10, 17, by norm_num⟩
private theorem exists_826 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 826 :=
  ⟨1, 10, 17, by norm_num⟩
private theorem exists_827 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 827 :=
  ⟨3, 13, 10, by norm_num⟩
private theorem exists_828 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 828 :=
  ⟨2, 10, 17, by norm_num⟩
private theorem exists_829 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 829 :=
  ⟨3, 12, 13, by norm_num⟩
private theorem exists_830 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 830 :=
  ⟨5, 5, 22, by norm_num⟩
private theorem exists_831 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 831 :=
  ⟨3, 10, 17, by norm_num⟩
private theorem exists_832 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 832 :=
  ⟨8, 14, 3, by norm_num⟩
private theorem exists_833 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 833 :=
  ⟨4, 12, 13, by norm_num⟩
private theorem exists_834 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 834 :=
  ⟨5, 14, 5, by norm_num⟩
private theorem exists_835 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 835 :=
  ⟨0, 14, 6, by norm_num⟩
private theorem exists_836 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 836 :=
  ⟨1, 14, 6, by norm_num⟩
private theorem exists_837 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 837 :=
  ⟨8, 9, 18, by norm_num⟩
private theorem exists_838 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 838 :=
  ⟨2, 14, 6, by norm_num⟩
private theorem exists_839 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 839 :=
  ⟨6, 3, 23, by norm_num⟩
private theorem exists_840 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 840 :=
  ⟨5, 10, 17, by norm_num⟩
private theorem exists_841 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 841 :=
  ⟨3, 14, 6, by norm_num⟩
private theorem exists_842 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 842 :=
  ⟨6, 13, 10, by norm_num⟩
private theorem exists_843 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 843 :=
  ⟨7, 5, 22, by norm_num⟩
private theorem exists_844 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 844 :=
  ⟨6, 12, 13, by norm_num⟩
private theorem exists_845 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 845 :=
  ⟨4, 14, 6, by norm_num⟩
private theorem exists_846 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 846 :=
  ⟨0, 4, 23, by norm_num⟩
private theorem exists_847 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 847 :=
  ⟨0, 7, 21, by norm_num⟩
private theorem exists_848 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 848 :=
  ⟨1, 7, 21, by norm_num⟩
private theorem exists_849 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 849 :=
  ⟨2, 4, 23, by norm_num⟩
private theorem exists_850 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 850 :=
  ⟨2, 7, 21, by norm_num⟩
private theorem exists_851 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 851 :=
  ⟨7, 12, 13, by norm_num⟩
private theorem exists_852 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 852 :=
  ⟨0, 0, 24, by norm_num⟩
private theorem exists_853 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 853 :=
  ⟨1, 0, 24, by norm_num⟩
private theorem exists_854 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 854 :=
  ⟨0, 14, 7, by norm_num⟩
private theorem exists_855 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 855 :=
  ⟨1, 14, 7, by norm_num⟩
private theorem exists_856 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 856 :=
  ⟨0, 1, 24, by norm_num⟩
private theorem exists_857 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 857 :=
  ⟨1, 1, 24, by norm_num⟩
private theorem exists_858 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 858 :=
  ⟨3, 0, 24, by norm_num⟩
private theorem exists_859 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 859 :=
  ⟨0, 6, 22, by norm_num⟩
private theorem exists_860 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 860 :=
  ⟨0, 11, 16, by norm_num⟩
private theorem exists_861 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 861 :=
  ⟨1, 11, 16, by norm_num⟩
private theorem exists_862 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 862 :=
  ⟨2, 6, 22, by norm_num⟩
private theorem exists_863 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 863 :=
  ⟨0, 12, 14, by norm_num⟩
private theorem exists_864 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 864 :=
  ⟨1, 12, 14, by norm_num⟩
private theorem exists_865 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 865 :=
  ⟨3, 6, 22, by norm_num⟩
private theorem exists_866 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 866 :=
  ⟨2, 12, 14, by norm_num⟩
private theorem exists_867 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 867 :=
  ⟨5, 0, 24, by norm_num⟩
private theorem exists_868 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 868 :=
  ⟨0, 2, 24, by norm_num⟩
private theorem exists_869 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 869 :=
  ⟨1, 2, 24, by norm_num⟩
private theorem exists_870 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 870 :=
  ⟨4, 11, 16, by norm_num⟩
private theorem exists_871 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 871 :=
  ⟨2, 2, 24, by norm_num⟩
private theorem exists_872 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 872 :=
  ⟨11, 14, 4, by norm_num⟩
private theorem exists_873 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 873 :=
  ⟨4, 12, 14, by norm_num⟩
private theorem exists_874 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 874 :=
  ⟨3, 2, 24, by norm_num⟩
private theorem exists_875 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 875 :=
  ⟨5, 11, 16, by norm_num⟩
private theorem exists_876 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 876 :=
  ⟨0, 14, 8, by norm_num⟩
private theorem exists_877 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 877 :=
  ⟨0, 10, 18, by norm_num⟩
private theorem exists_878 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 878 :=
  ⟨1, 10, 18, by norm_num⟩
private theorem exists_879 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 879 :=
  ⟨2, 14, 8, by norm_num⟩
private theorem exists_880 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 880 :=
  ⟨2, 10, 18, by norm_num⟩
private theorem exists_881 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 881 :=
  ⟨6, 11, 16, by norm_num⟩
private theorem exists_882 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 882 :=
  ⟨0, 5, 23, by norm_num⟩
private theorem exists_883 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 883 :=
  ⟨1, 5, 23, by norm_num⟩
private theorem exists_884 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 884 :=
  ⟨6, 12, 14, by norm_num⟩
private theorem exists_885 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 885 :=
  ⟨2, 5, 23, by norm_num⟩
private theorem exists_886 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 886 :=
  ⟨0, 13, 12, by norm_num⟩
private theorem exists_887 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 887 :=
  ⟨1, 13, 12, by norm_num⟩
private theorem exists_888 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 888 :=
  ⟨0, 3, 24, by norm_num⟩
private theorem exists_889 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 889 :=
  ⟨1, 3, 24, by norm_num⟩
private theorem exists_890 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 890 :=
  ⟨8, 14, 7, by norm_num⟩
private theorem exists_891 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 891 :=
  ⟨2, 3, 24, by norm_num⟩
private theorem exists_892 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 892 :=
  ⟨3, 13, 12, by norm_num⟩
private theorem exists_893 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 893 :=
  ⟨12, 5, 22, by norm_num⟩
private theorem exists_894 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 894 :=
  ⟨3, 3, 24, by norm_num⟩
private theorem exists_895 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 895 :=
  ⟨8, 6, 22, by norm_num⟩
private theorem exists_896 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 896 :=
  ⟨4, 13, 12, by norm_num⟩
private theorem exists_897 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 897 :=
  ⟨5, 5, 23, by norm_num⟩
private theorem exists_898 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 898 :=
  ⟨4, 3, 24, by norm_num⟩
private theorem exists_899 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 899 :=
  ⟨8, 12, 14, by norm_num⟩
private theorem exists_900 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 900 :=
  ⟨0, 15, 0, by norm_num⟩
private theorem exists_901 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 901 :=
  ⟨0, 14, 9, by norm_num⟩
private theorem exists_902 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 902 :=
  ⟨1, 14, 9, by norm_num⟩
private theorem exists_903 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 903 :=
  ⟨2, 15, 0, by norm_num⟩
private theorem exists_904 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 904 :=
  ⟨2, 14, 9, by norm_num⟩
private theorem exists_905 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 905 :=
  ⟨0, 15, 2, by norm_num⟩
private theorem exists_906 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 906 :=
  ⟨0, 12, 15, by norm_num⟩
private theorem exists_907 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 907 :=
  ⟨0, 8, 21, by norm_num⟩
private theorem exists_908 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 908 :=
  ⟨1, 8, 21, by norm_num⟩
private theorem exists_909 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 909 :=
  ⟨0, 11, 17, by norm_num⟩
private theorem exists_910 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 910 :=
  ⟨1, 11, 17, by norm_num⟩
private theorem exists_911 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 911 :=
  ⟨0, 7, 22, by norm_num⟩
private theorem exists_912 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 912 :=
  ⟨0, 15, 3, by norm_num⟩
private theorem exists_913 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 913 :=
  ⟨1, 15, 3, by norm_num⟩
private theorem exists_914 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 914 :=
  ⟨0, 9, 20, by norm_num⟩
private theorem exists_915 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 915 :=
  ⟨1, 9, 20, by norm_num⟩
private theorem exists_916 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 916 :=
  ⟨0, 4, 24, by norm_num⟩
private theorem exists_917 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 917 :=
  ⟨1, 4, 24, by norm_num⟩
private theorem exists_918 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 918 :=
  ⟨3, 15, 3, by norm_num⟩
private theorem exists_919 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 919 :=
  ⟨2, 4, 24, by norm_num⟩
private theorem exists_920 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 920 :=
  ⟨3, 9, 20, by norm_num⟩
private theorem exists_921 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 921 :=
  ⟨4, 7, 22, by norm_num⟩
private theorem exists_922 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 922 :=
  ⟨0, 15, 4, by norm_num⟩
private theorem exists_923 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 923 :=
  ⟨0, 13, 13, by norm_num⟩
private theorem exists_924 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 924 :=
  ⟨1, 13, 13, by norm_num⟩
private theorem exists_925 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 925 :=
  ⟨0, 0, 25, by norm_num⟩
private theorem exists_926 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 926 :=
  ⟨0, 6, 23, by norm_num⟩
private theorem exists_927 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 927 :=
  ⟨1, 6, 23, by norm_num⟩
private theorem exists_928 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 928 :=
  ⟨2, 0, 25, by norm_num⟩
private theorem exists_929 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 929 :=
  ⟨0, 1, 25, by norm_num⟩
private theorem exists_930 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 930 :=
  ⟨1, 1, 25, by norm_num⟩
private theorem exists_931 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 931 :=
  ⟨3, 0, 25, by norm_num⟩
private theorem exists_932 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 932 :=
  ⟨0, 10, 19, by norm_num⟩
private theorem exists_933 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 933 :=
  ⟨1, 10, 19, by norm_num⟩
private theorem exists_934 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 934 :=
  ⟨7, 12, 15, by norm_num⟩
private theorem exists_935 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 935 :=
  ⟨0, 15, 5, by norm_num⟩
private theorem exists_936 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 936 :=
  ⟨1, 15, 5, by norm_num⟩
private theorem exists_937 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 937 :=
  ⟨5, 15, 4, by norm_num⟩
private theorem exists_938 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 938 :=
  ⟨2, 15, 5, by norm_num⟩
private theorem exists_939 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 939 :=
  ⟨4, 1, 25, by norm_num⟩
private theorem exists_940 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 940 :=
  ⟨5, 0, 25, by norm_num⟩
private theorem exists_941 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 941 :=
  ⟨0, 2, 25, by norm_num⟩
private theorem exists_942 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 942 :=
  ⟨1, 2, 25, by norm_num⟩
private theorem exists_943 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 943 :=
  ⟨6, 15, 4, by norm_num⟩
private theorem exists_944 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 944 :=
  ⟨2, 2, 25, by norm_num⟩
private theorem exists_945 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 945 :=
  ⟨4, 15, 5, by norm_num⟩
private theorem exists_946 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 946 :=
  ⟨6, 0, 25, by norm_num⟩
private theorem exists_947 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 947 :=
  ⟨3, 2, 25, by norm_num⟩
private theorem exists_948 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 948 :=
  ⟨8, 15, 3, by norm_num⟩
private theorem exists_949 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 949 :=
  ⟨17, 14, 3, by norm_num⟩
private theorem exists_950 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 950 :=
  ⟨5, 15, 5, by norm_num⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876)
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901)
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926)
  exact block_926_950 n h926 hN

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 950 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
