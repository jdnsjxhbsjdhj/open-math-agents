import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1 at n = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_851 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 851 + r :=
  ⟨1, 5, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 852 + r :=
  ⟨0, 5, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 853 + r :=
  ⟨1, 5, 829, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 854 + r :=
  ⟨0, 5, 829, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 855 + r :=
  ⟨2, 2, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 856 + r :=
  ⟨1, 2, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 857 + r :=
  ⟨0, 2, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 858 + r :=
  ⟨0, 7, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 859 + r :=
  ⟨1, 7, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 860 + r :=
  ⟨0, 7, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 861 + r :=
  ⟨0, 2, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 862 + r :=
  ⟨0, 3, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 863 + r :=
  ⟨0, 2, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 864 + r :=
  ⟨0, 5, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 865 + r :=
  ⟨1, 3, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 866 + r :=
  ⟨0, 3, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 867 + r :=
  ⟨0, 2, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 868 + r :=
  ⟨0, 3, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 869 + r :=
  ⟨1, 7, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 870 + r :=
  ⟨0, 7, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 871 + r :=
  ⟨1, 3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 872 + r :=
  ⟨0, 3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 873 + r :=
  ⟨3, 7, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 874 + r :=
  ⟨2, 7, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 875 + r :=
  ⟨1, 7, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 876 + r :=
  ⟨0, 7, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 877 + r :=
  ⟨1, 5, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 878 + r :=
  ⟨0, 5, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 879 + r :=
  ⟨2, 2, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 880 + r :=
  ⟨1, 2, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 881 + r :=
  ⟨0, 2, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 882 + r :=
  ⟨0, 5, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 883 + r :=
  ⟨1, 5, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 884 + r :=
  ⟨0, 5, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 885 + r :=
  ⟨0, 2, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 886 + r :=
  ⟨0, 3, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 887 + r :=
  ⟨0, 2, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 888 + r :=
  ⟨0, 5, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 889 + r :=
  ⟨1, 3, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 890 + r :=
  ⟨0, 3, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 891 + r :=
  ⟨0, 2, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 892 + r :=
  ⟨0, 3, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 893 + r :=
  ⟨1, 11, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 894 + r :=
  ⟨0, 11, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 895 + r :=
  ⟨1, 3, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 896 + r :=
  ⟨0, 3, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 897 + r :=
  ⟨3, 29, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 898 + r :=
  ⟨2, 29, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 899 + r :=
  ⟨1, 29, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 900 + r :=
  ⟨0, 29, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 901 + r :=
  ⟨1, 5, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 902 + r :=
  ⟨0, 5, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 903 + r :=
  ⟨3, 5, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 904 + r :=
  ⟨2, 5, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 905 + r :=
  ⟨1, 5, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 906 + r :=
  ⟨0, 5, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 907 + r :=
  ⟨1, 5, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 908 + r :=
  ⟨0, 5, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 909 + r :=
  ⟨2, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 910 + r :=
  ⟨1, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 911 + r :=
  ⟨0, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 912 + r :=
  ⟨0, 5, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 913 + r :=
  ⟨1, 29, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 914 + r :=
  ⟨0, 29, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 915 + r :=
  ⟨0, 2, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 916 + r :=
  ⟨0, 3, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 917 + r :=
  ⟨1, 11, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 918 + r :=
  ⟨0, 11, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 919 + r :=
  ⟨1, 3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 920 + r :=
  ⟨0, 3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 921 + r :=
  ⟨2, 2, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 922 + r :=
  ⟨1, 2, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 923 + r :=
  ⟨0, 2, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 924 + r :=
  ⟨0, 19, 563, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 925 + r :=
  ⟨1, 7, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 926 + r :=
  ⟨0, 7, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 927 + r :=
  ⟨1, 3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 928 + r :=
  ⟨0, 3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 929 + r :=
  ⟨1, 7, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 930 + r :=
  ⟨0, 7, 881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 931 + r :=
  ⟨1, 5, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 932 + r :=
  ⟨0, 5, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 933 + r :=
  ⟨0, 2, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 934 + r :=
  ⟨2, 5, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 935 + r :=
  ⟨1, 5, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 936 + r :=
  ⟨0, 5, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 937 + r :=
  ⟨1, 3, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 938 + r :=
  ⟨0, 3, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 939 + r :=
  ⟨2, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 940 + r :=
  ⟨1, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 941 + r :=
  ⟨0, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 942 + r :=
  ⟨0, 11, 821, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 943 + r :=
  ⟨1, 5, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 944 + r :=
  ⟨0, 5, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 945 + r :=
  ⟨0, 2, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 946 + r :=
  ⟨0, 3, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 947 + r :=
  ⟨1, 11, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 948 + r :=
  ⟨0, 11, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 949 + r :=
  ⟨1, 3, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 950 + r :=
  ⟨0, 3, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 951 + r :=
  ⟨0, 2, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 952 + r :=
  ⟨2, 5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 953 + r :=
  ⟨1, 5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 954 + r :=
  ⟨0, 5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 955 + r :=
  ⟨1, 3, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 956 + r :=
  ⟨0, 3, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 957 + r :=
  ⟨0, 2, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 958 + r :=
  ⟨2, 7, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 959 + r :=
  ⟨1, 7, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 960 + r :=
  ⟨0, 7, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 961 + r :=
  ⟨1, 3, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 962 + r :=
  ⟨0, 3, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 963 + r :=
  ⟨0, 31, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 964 + r :=
  ⟨0, 31, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 965 + r :=
  ⟨1, 5, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 966 + r :=
  ⟨0, 5, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 967 + r :=
  ⟨1, 7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 968 + r :=
  ⟨0, 7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 969 + r :=
  ⟨2, 2, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 970 + r :=
  ⟨1, 2, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 971 + r :=
  ⟨0, 2, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 972 + r :=
  ⟨0, 5, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 973 + r :=
  ⟨1, 11, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 974 + r :=
  ⟨0, 11, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 975 + r :=
  ⟨0, 2, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 976 + r :=
  ⟨0, 3, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 977 + r :=
  ⟨1, 5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 978 + r :=
  ⟨0, 5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 979 + r :=
  ⟨1, 3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 980 + r :=
  ⟨0, 3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 981 + r :=
  ⟨0, 2, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 982 + r :=
  ⟨2, 11, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 983 + r :=
  ⟨1, 11, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 984 + r :=
  ⟨0, 11, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 985 + r :=
  ⟨1, 3, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 986 + r :=
  ⟨0, 3, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 987 + r :=
  ⟨0, 2, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 988 + r :=
  ⟨2, 7, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 989 + r :=
  ⟨1, 7, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 990 + r :=
  ⟨0, 7, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 991 + r :=
  ⟨1, 3, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 992 + r :=
  ⟨0, 3, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 993 + r :=
  ⟨2, 2, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 994 + r :=
  ⟨1, 2, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 995 + r :=
  ⟨0, 2, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 996 + r :=
  ⟨0, 5, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 997 + r :=
  ⟨1, 11, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 998 + r :=
  ⟨0, 11, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 999 + r :=
  ⟨1, 3, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1000 + r :=
  ⟨0, 3, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000

private theorem of_range (n : ℕ) (hlo : 851 ≤ n) (hN : n ≤ 1000) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n hlo (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  exact block_976_1000 n h976 hN h0

def H1 : Prop := ∀ n : ℕ, 850 < n → n ≤ 1000 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 851 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1
