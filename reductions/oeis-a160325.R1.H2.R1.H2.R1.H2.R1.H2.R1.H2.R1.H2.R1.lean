import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 951 :=
  ⟨0, 15, 6, by norm_num⟩
private theorem exists_952 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 952 :=
  ⟨0, 5, 24, by norm_num⟩
private theorem exists_953 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 953 :=
  ⟨1, 5, 24, by norm_num⟩
private theorem exists_954 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 954 :=
  ⟨2, 15, 6, by norm_num⟩
private theorem exists_955 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 955 :=
  ⟨2, 5, 24, by norm_num⟩
private theorem exists_956 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 956 :=
  ⟨5, 2, 25, by norm_num⟩
private theorem exists_957 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 957 :=
  ⟨3, 15, 6, by norm_num⟩
private theorem exists_958 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 958 :=
  ⟨3, 5, 24, by norm_num⟩
private theorem exists_959 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 959 :=
  ⟨8, 13, 13, by norm_num⟩
private theorem exists_960 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 960 :=
  ⟨0, 14, 11, by norm_num⟩
private theorem exists_961 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 961 :=
  ⟨0, 3, 25, by norm_num⟩
private theorem exists_962 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 962 :=
  ⟨1, 3, 25, by norm_num⟩
private theorem exists_963 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 963 :=
  ⟨0, 13, 14, by norm_num⟩
private theorem exists_964 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 964 :=
  ⟨1, 13, 14, by norm_num⟩
private theorem exists_965 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 965 :=
  ⟨8, 1, 25, by norm_num⟩
private theorem exists_966 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 966 :=
  ⟨2, 13, 14, by norm_num⟩
private theorem exists_967 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 967 :=
  ⟨3, 3, 25, by norm_num⟩
private theorem exists_968 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 968 :=
  ⟨8, 10, 19, by norm_num⟩
private theorem exists_969 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 969 :=
  ⟨3, 13, 14, by norm_num⟩
private theorem exists_970 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 970 :=
  ⟨0, 15, 7, by norm_num⟩
private theorem exists_971 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 971 :=
  ⟨0, 8, 22, by norm_num⟩
private theorem exists_972 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 972 :=
  ⟨1, 8, 22, by norm_num⟩
private theorem exists_973 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 973 :=
  ⟨2, 15, 7, by norm_num⟩
private theorem exists_974 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 974 :=
  ⟨2, 8, 22, by norm_num⟩
private theorem exists_975 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 975 :=
  ⟨0, 9, 21, by norm_num⟩
private theorem exists_976 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 976 :=
  ⟨1, 9, 21, by norm_num⟩
private theorem exists_977 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 977 :=
  ⟨3, 8, 22, by norm_num⟩
private theorem exists_978 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 978 :=
  ⟨0, 7, 23, by norm_num⟩
private theorem exists_979 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 979 :=
  ⟨1, 7, 23, by norm_num⟩
private theorem exists_980 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 980 :=
  ⟨4, 15, 7, by norm_num⟩
private theorem exists_981 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 981 :=
  ⟨2, 7, 23, by norm_num⟩
private theorem exists_982 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 982 :=
  ⟨6, 3, 25, by norm_num⟩
private theorem exists_983 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 983 :=
  ⟨12, 15, 2, by norm_num⟩
private theorem exists_984 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 984 :=
  ⟨3, 7, 23, by norm_num⟩
private theorem exists_985 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 985 :=
  ⟨4, 9, 21, by norm_num⟩
private theorem exists_986 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 986 :=
  ⟨5, 8, 22, by norm_num⟩
private theorem exists_987 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 987 :=
  ⟨8, 15, 6, by norm_num⟩
private theorem exists_988 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 988 :=
  ⟨4, 7, 23, by norm_num⟩
private theorem exists_989 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 989 :=
  ⟨0, 4, 25, by norm_num⟩
private theorem exists_990 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 990 :=
  ⟨0, 10, 20, by norm_num⟩
private theorem exists_991 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 991 :=
  ⟨1, 10, 20, by norm_num⟩
private theorem exists_992 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 992 :=
  ⟨0, 15, 8, by norm_num⟩
private theorem exists_993 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 993 :=
  ⟨1, 15, 8, by norm_num⟩
private theorem exists_994 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 994 :=
  ⟨0, 14, 12, by norm_num⟩
private theorem exists_995 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 995 :=
  ⟨1, 14, 12, by norm_num⟩
private theorem exists_996 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 996 :=
  ⟨0, 6, 24, by norm_num⟩
private theorem exists_997 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 997 :=
  ⟨1, 6, 24, by norm_num⟩
private theorem exists_998 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 998 :=
  ⟨3, 15, 8, by norm_num⟩
private theorem exists_999 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 999 :=
  ⟨2, 6, 24, by norm_num⟩
private theorem exists_1000 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1000 :=
  ⟨3, 14, 12, by norm_num⟩
private theorem exists_1001 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1001 :=
  ⟨0, 0, 26, by norm_num⟩
private theorem exists_1002 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1002 :=
  ⟨1, 0, 26, by norm_num⟩
private theorem exists_1003 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1003 :=
  ⟨7, 9, 21, by norm_num⟩
private theorem exists_1004 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1004 :=
  ⟨2, 0, 26, by norm_num⟩
private theorem exists_1005 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1005 :=
  ⟨0, 1, 26, by norm_num⟩
private theorem exists_1006 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1006 :=
  ⟨0, 13, 15, by norm_num⟩
private theorem exists_1007 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1007 :=
  ⟨1, 13, 15, by norm_num⟩
private theorem exists_1008 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1008 :=
  ⟨2, 1, 26, by norm_num⟩
private theorem exists_1009 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1009 :=
  ⟨2, 13, 15, by norm_num⟩
private theorem exists_1010 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1010 :=
  ⟨6, 4, 25, by norm_num⟩
private theorem exists_1011 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1011 :=
  ⟨3, 1, 26, by norm_num⟩
private theorem exists_1012 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1012 :=
  ⟨3, 13, 15, by norm_num⟩
private theorem exists_1013 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1013 :=
  ⟨6, 15, 8, by norm_num⟩
private theorem exists_1014 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1014 :=
  ⟨8, 7, 23, by norm_num⟩
private theorem exists_1015 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1015 :=
  ⟨4, 1, 26, by norm_num⟩
private theorem exists_1016 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1016 :=
  ⟨0, 11, 19, by norm_num⟩
private theorem exists_1017 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1017 :=
  ⟨0, 2, 26, by norm_num⟩
private theorem exists_1018 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1018 :=
  ⟨1, 2, 26, by norm_num⟩
private theorem exists_1019 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1019 :=
  ⟨2, 11, 19, by norm_num⟩
private theorem exists_1020 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1020 :=
  ⟨2, 2, 26, by norm_num⟩
private theorem exists_1021 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1021 :=
  ⟨5, 13, 15, by norm_num⟩
private theorem exists_1022 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1022 :=
  ⟨3, 11, 19, by norm_num⟩
private theorem exists_1023 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1023 :=
  ⟨3, 2, 26, by norm_num⟩
private theorem exists_1024 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1024 :=
  ⟨0, 16, 0, by norm_num⟩
private theorem exists_1025 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1025 :=
  ⟨0, 5, 25, by norm_num⟩
private theorem exists_1026 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1026 :=
  ⟨1, 5, 25, by norm_num⟩
private theorem exists_1027 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1027 :=
  ⟨2, 16, 0, by norm_num⟩
private theorem exists_1028 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1028 :=
  ⟨2, 5, 25, by norm_num⟩
private theorem exists_1029 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1029 :=
  ⟨0, 16, 2, by norm_num⟩
private theorem exists_1030 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1030 :=
  ⟨1, 16, 2, by norm_num⟩
private theorem exists_1031 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1031 :=
  ⟨0, 14, 13, by norm_num⟩
private theorem exists_1032 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1032 :=
  ⟨1, 14, 13, by norm_num⟩
private theorem exists_1033 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1033 :=
  ⟨7, 1, 26, by norm_num⟩
private theorem exists_1034 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1034 :=
  ⟨2, 14, 13, by norm_num⟩
private theorem exists_1035 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1035 :=
  ⟨3, 16, 2, by norm_num⟩
private theorem exists_1036 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1036 :=
  ⟨0, 16, 3, by norm_num⟩
private theorem exists_1037 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1037 :=
  ⟨0, 3, 26, by norm_num⟩
private theorem exists_1038 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1038 :=
  ⟨0, 8, 23, by norm_num⟩
private theorem exists_1039 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1039 :=
  ⟨0, 9, 22, by norm_num⟩
private theorem exists_1040 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1040 :=
  ⟨1, 9, 22, by norm_num⟩
private theorem exists_1041 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1041 :=
  ⟨2, 8, 23, by norm_num⟩
private theorem exists_1042 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1042 :=
  ⟨2, 9, 22, by norm_num⟩
private theorem exists_1043 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1043 :=
  ⟨3, 3, 26, by norm_num⟩
private theorem exists_1044 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1044 :=
  ⟨3, 8, 23, by norm_num⟩
private theorem exists_1045 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1045 :=
  ⟨0, 15, 10, by norm_num⟩
private theorem exists_1046 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1046 :=
  ⟨0, 16, 4, by norm_num⟩
private theorem exists_1047 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1047 :=
  ⟨1, 16, 4, by norm_num⟩
private theorem exists_1048 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1048 :=
  ⟨0, 7, 24, by norm_num⟩
private theorem exists_1049 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1049 :=
  ⟨1, 7, 24, by norm_num⟩
private theorem exists_1050 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1050 :=
  ⟨6, 16, 2, by norm_num⟩
private theorem exists_1051 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1051 :=
  ⟨0, 10, 21, by norm_num⟩
private theorem exists_1052 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1052 :=
  ⟨0, 13, 16, by norm_num⟩
private theorem exists_1053 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1053 :=
  ⟨0, 12, 18, by norm_num⟩
private theorem exists_1054 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1054 :=
  ⟨1, 12, 18, by norm_num⟩
private theorem exists_1055 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1055 :=
  ⟨2, 13, 16, by norm_num⟩
private theorem exists_1056 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1056 :=
  ⟨2, 12, 18, by norm_num⟩
private theorem exists_1057 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1057 :=
  ⟨3, 10, 21, by norm_num⟩
private theorem exists_1058 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1058 :=
  ⟨3, 13, 16, by norm_num⟩
private theorem exists_1059 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1059 :=
  ⟨0, 16, 5, by norm_num⟩
private theorem exists_1060 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1060 :=
  ⟨1, 16, 5, by norm_num⟩
private theorem exists_1061 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1061 :=
  ⟨4, 10, 21, by norm_num⟩
private theorem exists_1062 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1062 :=
  ⟨2, 16, 5, by norm_num⟩
private theorem exists_1063 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1063 :=
  ⟨4, 12, 18, by norm_num⟩
private theorem exists_1064 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1064 :=
  ⟨7, 16, 3, by norm_num⟩
private theorem exists_1065 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1065 :=
  ⟨0, 4, 26, by norm_num⟩
private theorem exists_1066 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1066 :=
  ⟨1, 4, 26, by norm_num⟩
private theorem exists_1067 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1067 :=
  ⟨5, 13, 16, by norm_num⟩
private theorem exists_1068 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1068 :=
  ⟨2, 4, 26, by norm_num⟩
private theorem exists_1069 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1069 :=
  ⟨0, 6, 25, by norm_num⟩
private theorem exists_1070 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1070 :=
  ⟨1, 6, 25, by norm_num⟩
private theorem exists_1071 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1071 :=
  ⟨0, 14, 14, by norm_num⟩
private theorem exists_1072 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1072 :=
  ⟨1, 14, 14, by norm_num⟩
private theorem exists_1073 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1073 :=
  ⟨6, 13, 16, by norm_num⟩
private theorem exists_1074 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1074 :=
  ⟨0, 11, 20, by norm_num⟩
private theorem exists_1075 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1075 :=
  ⟨0, 16, 6, by norm_num⟩
private theorem exists_1076 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1076 :=
  ⟨0, 15, 11, by norm_num⟩
private theorem exists_1077 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1077 :=
  ⟨1, 15, 11, by norm_num⟩
private theorem exists_1078 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1078 :=
  ⟨2, 16, 6, by norm_num⟩
private theorem exists_1079 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1079 :=
  ⟨2, 15, 11, by norm_num⟩
private theorem exists_1080 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1080 :=
  ⟨0, 0, 27, by norm_num⟩
private theorem exists_1081 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1081 :=
  ⟨1, 0, 27, by norm_num⟩
private theorem exists_1082 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1082 :=
  ⟨3, 15, 11, by norm_num⟩
private theorem exists_1083 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1083 :=
  ⟨2, 0, 27, by norm_num⟩
private theorem exists_1084 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1084 :=
  ⟨0, 1, 27, by norm_num⟩
private theorem exists_1085 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1085 :=
  ⟨1, 1, 27, by norm_num⟩
private theorem exists_1086 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1086 :=
  ⟨3, 0, 27, by norm_num⟩
private theorem exists_1087 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1087 :=
  ⟨2, 1, 27, by norm_num⟩
private theorem exists_1088 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1088 :=
  ⟨8, 13, 16, by norm_num⟩
private theorem exists_1089 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1089 :=
  ⟨5, 11, 20, by norm_num⟩
private theorem exists_1090 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1090 :=
  ⟨3, 1, 27, by norm_num⟩
private theorem exists_1091 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1091 :=
  ⟨5, 15, 11, by norm_num⟩
private theorem exists_1092 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1092 :=
  ⟨6, 14, 14, by norm_num⟩
private theorem exists_1093 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1093 :=
  ⟨7, 4, 26, by norm_num⟩
private theorem exists_1094 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1094 :=
  ⟨0, 16, 7, by norm_num⟩
private theorem exists_1095 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1095 :=
  ⟨1, 16, 7, by norm_num⟩
private theorem exists_1096 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1096 :=
  ⟨0, 2, 27, by norm_num⟩
private theorem exists_1097 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1097 :=
  ⟨1, 2, 27, by norm_num⟩
private theorem exists_1098 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1098 :=
  ⟨9, 12, 18, by norm_num⟩
private theorem exists_1099 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1099 :=
  ⟨2, 2, 27, by norm_num⟩
private theorem exists_1100 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1100 :=
  ⟨3, 16, 7, by norm_num⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026)
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051)
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076)
  exact block_1076_1100 n h1076 hN

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 1100 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
