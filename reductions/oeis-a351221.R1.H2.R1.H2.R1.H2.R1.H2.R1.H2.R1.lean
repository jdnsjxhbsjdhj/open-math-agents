import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 901 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 30, by norm_num, by norm_num⟩
private theorem exists_902 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 902 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 30, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 903 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 7, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 904 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 82, 328, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 905 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 29, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 906 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 29, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 907 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 194, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 908 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 30, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 909 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 28, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 910 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 28, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 911 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 5, 55, 1884, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 912 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 20, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 913 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 20, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 914 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 11, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 915 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 7, 814, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 916 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 79, 418, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 917 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 1, 174, 3010, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 918 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 27, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 919 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 24, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 920 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 24, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 921 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 23, 11, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 922 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 7, 79, 6512, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 923 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 236, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 924 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 11, 299, 3822, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 925 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 14, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 926 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 14, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 927 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 30, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 928 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 30, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 929 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 7, 243, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 930 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨13, 1, 1432, 39401, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 931 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 28, 1319, 1821, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 932 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 29, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 933 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 14, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 934 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 130, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 935 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 9, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 936 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 23, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 937 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 19, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 938 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 13, 145, 2604, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 939 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 47, 762, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 940 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 39, 29, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 941 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 39, 29, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 942 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 41, 786, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 943 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 263, 4275, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 944 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 175, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 945 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 27, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 946 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 27, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 947 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 39, 35, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 948 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 23, 43, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 949 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 2, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 950 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 79, 6025, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 951 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 10, 79, 3656, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 952 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 14, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 953 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 21, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 954 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 15, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 955 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 15, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 956 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 26, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 957 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 4, 665, 14646, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 958 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 8, 365, 21453, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 959 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 3, 181, 10339, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 960 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 44, 784, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 961 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 31, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 962 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 31, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 963 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 31, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 964 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 30, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 965 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 30, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 966 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 29, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 967 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 29, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 968 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 25, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 969 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 31, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 970 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 31, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 971 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 8, 343, 2165, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 972 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 30, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 973 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 28, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 974 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 13, 832, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 975 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 11, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 976 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 20, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 977 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 250, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 978 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 21, 176, 20701, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 979 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 73, 455, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 980 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 12, 395, 7119, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 981 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 15, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 982 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 206, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 983 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 24, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 984 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 10, 127, 991, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 985 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 16, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 986 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 16, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 987 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 22, 199, 11725, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 988 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 31, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 989 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 31, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 990 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 85, 328, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 991 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 30, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 992 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 7, 243, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 993 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 16, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 994 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 7, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 995 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 89, 69, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 996 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 22, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 997 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 22, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 998 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 12, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 999 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 20, 343, 53653, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1000 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 28, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1001 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 1, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1002 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 1, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1003 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 146, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1004 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 2, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1005 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 2, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1006 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 15, 247, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1007 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 15, 247, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1008 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 210, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1009 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 3, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1010 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 3, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1011 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 49, 787, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1012 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 16, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1013 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 19, 411, 1645, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1014 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 37, 653, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1015 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨25, 22, 6263, 44968, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1016 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 4, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1017 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 4, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1018 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 17, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1019 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 26, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1020 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 26, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1021 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨23, 23, 86, 388582, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1022 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 5, 792, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1023 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 13, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1024 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 32, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1025 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 32, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1026 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 32, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1027 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 65, 597, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1028 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 30, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1029 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨13, 16, 1189, 57176, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1030 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 29, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1031 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 9, 239, 5824, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1032 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 32, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1033 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 32, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1034 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 86, 9, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1035 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 222, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1036 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 6, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1037 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 6, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1038 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 53, 777, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1039 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 9, 29, 449, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1040 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 80, 492, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1041 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 23, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1042 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 23, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1043 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 19, 868, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1044 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 83, 435, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1045 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 3, 17, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1046 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 2, 821, 1581, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1047 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 9, 275, 5246, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1048 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 42, 575, 79109, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1049 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 7, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1050 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 7, by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026)
  exact block_1026_1050 n h1026 hN

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 1050 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
