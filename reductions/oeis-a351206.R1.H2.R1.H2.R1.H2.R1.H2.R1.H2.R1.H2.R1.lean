import OMAReductions.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351206.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1020 (cases in [871, 1020]). -/

namespace OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_871 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 871 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 4, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 872 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 5, 10, 10, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 873 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 874 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 5, 11, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 875 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 6, 9, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 876 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 877 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 878 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 879 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 880 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 881 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 5, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 882 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 5, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 883 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 5, 12, 171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 884 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 5, 12, 171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 885 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 1, 10, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 886 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 1, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 887 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 2, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 888 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 5, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 889 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 5, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 890 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 6, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 891 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 3, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 892 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 3, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 893 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 894 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 895 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 896 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 6, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 897 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 5, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 898 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 4, 7, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 899 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 900 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 0, 11, 28, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 901 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 1, 11, 28, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 902 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 4, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 903 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 4, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 904 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 4, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 905 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 4, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 906 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 1, 6, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 907 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 4, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 908 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 4, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 909 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 910 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 911 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 6, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 912 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 5, 8, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 913 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 4, 7, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 914 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 0, 1, 21, 232, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 915 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 2, 19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 916 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 2, 11, 28, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 917 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 11, 20, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 918 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 1, 4, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 919 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 920 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 4, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 921 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 922 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 5, 5, 20, 179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 923 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 4, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 924 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 10, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 925 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 926 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 927 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 928 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 929 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 930 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 931 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 10, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 932 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 0, 24, 31, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 933 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 10, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 934 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 7, 10, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 935 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 936 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 4, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 937 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 5, 1, 8, 55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 938 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 5, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 939 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 3, 10, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 940 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 6, 9, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 941 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 5, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 942 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 943 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 3, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 944 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 945 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 946 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 947 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 948 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 949 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 950 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 951 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 952 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 5, 22, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 953 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 0, 11, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 954 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 5, 11, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 955 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 1, 10, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 956 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 957 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 958 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 959 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 960 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 4, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 961 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 4, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 962 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 5, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 963 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 964 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 9, 18, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 965 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 966 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 13, 18, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 967 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 6, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 968 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 969 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 970 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 971 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 1, 6, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 972 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 973 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 974 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 975 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 7, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 976 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 4, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 977 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 1, 13, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 978 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 979 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 5, 1, 1, 64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 980 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 9, 18, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 981 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 7, 8, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 982 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 7, 14, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 983 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 984 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 985 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 986 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 8, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 987 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 2, 3, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 988 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 989 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 11, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 990 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 991 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 11, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 992 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 11, 16, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 993 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 994 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 995 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 7, 7, 104, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 996 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 8, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 997 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 7, 20, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 998 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 999 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1000 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1001 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1002 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 3, 23, 40, 365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1003 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 0, 3, 4, 1197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1004 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 8, 10, 98, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1005 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 11, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1006 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 6, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1007 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1008 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 0, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1009 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 1, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1010 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 1, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1011 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 1, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1012 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 7, 20, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1013 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 0, 20, 31, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1014 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1015 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 11, 20, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1016 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 6, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1017 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 1, 34, 35, 435, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1018 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 12, 13, 165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1019 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 16, 21, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1020 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 4, 4, 6, by norm_num, by norm_num, by norm_num⟩

private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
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
private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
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
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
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
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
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
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020

private theorem of_range (n : ℕ) (hlo : 871 ≤ n) (hN : n ≤ 1020) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  rcases Nat.lt_or_ge n 896 with h896 | h896
  · exact block_871_895 n hlo (Nat.lt_succ_iff.mp h896)
  rcases Nat.lt_or_ge n 921 with h921 | h921
  · exact block_896_920 n h896 (Nat.lt_succ_iff.mp h921)
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n h921 (Nat.lt_succ_iff.mp h946)
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971)
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996)
  exact block_996_1020 n h996 hN

def H1 : Prop := ∀ n : ℕ, 870 < n → n ≤ 1020 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

def H2 : Prop := ∀ n : ℕ, 1020 < n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 871 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1020
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
