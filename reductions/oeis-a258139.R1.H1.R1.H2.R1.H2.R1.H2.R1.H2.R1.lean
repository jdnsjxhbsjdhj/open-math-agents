import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1001 + r :=
  ⟨0, 2, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1002 + r :=
  ⟨0, 5, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1003 + r :=
  ⟨1, 11, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1004 + r :=
  ⟨0, 11, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1005 + r :=
  ⟨1, 3, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1006 + r :=
  ⟨0, 3, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1007 + r :=
  ⟨1, 5, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1008 + r :=
  ⟨0, 5, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1009 + r :=
  ⟨4, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1010 + r :=
  ⟨3, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1011 + r :=
  ⟨2, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1012 + r :=
  ⟨1, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1013 + r :=
  ⟨0, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1014 + r :=
  ⟨0, 19, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1015 + r :=
  ⟨1, 5, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1016 + r :=
  ⟨0, 5, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1017 + r :=
  ⟨0, 2, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1018 + r :=
  ⟨0, 3, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1019 + r :=
  ⟨1, 7, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1020 + r :=
  ⟨0, 7, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1021 + r :=
  ⟨1, 3, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1022 + r :=
  ⟨0, 3, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1023 + r :=
  ⟨0, 2, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1024 + r :=
  ⟨1, 2, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1025 + r :=
  ⟨0, 2, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1026 + r :=
  ⟨0, 7, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1027 + r :=
  ⟨1, 3, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1028 + r :=
  ⟨0, 3, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1029 + r :=
  ⟨1, 3, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1030 + r :=
  ⟨0, 3, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1031 + r :=
  ⟨1, 7, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1032 + r :=
  ⟨0, 7, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1033 + r :=
  ⟨1, 5, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1034 + r :=
  ⟨0, 5, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1035 + r :=
  ⟨0, 2, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1036 + r :=
  ⟨1, 2, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1037 + r :=
  ⟨0, 2, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1038 + r :=
  ⟨0, 5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1039 + r :=
  ⟨1, 3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1040 + r :=
  ⟨0, 3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1041 + r :=
  ⟨1, 3, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1042 + r :=
  ⟨0, 3, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1043 + r :=
  ⟨0, 2, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1044 + r :=
  ⟨0, 5, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1045 + r :=
  ⟨1, 5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1046 + r :=
  ⟨0, 5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1047 + r :=
  ⟨1, 3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1048 + r :=
  ⟨0, 3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1049 + r :=
  ⟨1, 11, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1050 + r :=
  ⟨0, 11, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1051 + r :=
  ⟨1, 13, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1052 + r :=
  ⟨0, 13, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1053 + r :=
  ⟨0, 2, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1054 + r :=
  ⟨1, 2, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1055 + r :=
  ⟨0, 2, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1056 + r :=
  ⟨0, 5, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1057 + r :=
  ⟨1, 3, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1058 + r :=
  ⟨0, 3, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1059 + r :=
  ⟨1, 3, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1060 + r :=
  ⟨0, 3, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1061 + r :=
  ⟨1, 7, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1062 + r :=
  ⟨0, 7, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1063 + r :=
  ⟨1, 5, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1064 + r :=
  ⟨0, 5, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1065 + r :=
  ⟨0, 2, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1066 + r :=
  ⟨1, 2, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1067 + r :=
  ⟨0, 2, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1068 + r :=
  ⟨0, 7, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1069 + r :=
  ⟨1, 3, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1070 + r :=
  ⟨0, 3, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1071 + r :=
  ⟨1, 3, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1072 + r :=
  ⟨0, 3, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1073 + r :=
  ⟨0, 2, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1074 + r :=
  ⟨0, 5, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1075 + r :=
  ⟨1, 5, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1076 + r :=
  ⟨0, 5, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1077 + r :=
  ⟨1, 3, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1078 + r :=
  ⟨0, 3, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1079 + r :=
  ⟨1, 7, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1080 + r :=
  ⟨0, 7, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1081 + r :=
  ⟨1, 7, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1082 + r :=
  ⟨0, 7, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1083 + r :=
  ⟨3, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1084 + r :=
  ⟨2, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1085 + r :=
  ⟨1, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1086 + r :=
  ⟨0, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1087 + r :=
  ⟨1, 5, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1088 + r :=
  ⟨0, 5, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1089 + r :=
  ⟨2, 2, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1090 + r :=
  ⟨1, 2, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1091 + r :=
  ⟨0, 2, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1092 + r :=
  ⟨0, 11, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1093 + r :=
  ⟨1, 5, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1094 + r :=
  ⟨0, 5, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1095 + r :=
  ⟨0, 2, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1096 + r :=
  ⟨0, 3, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1097 + r :=
  ⟨0, 2, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1098 + r :=
  ⟨0, 7, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1099 + r :=
  ⟨1, 3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1100 + r :=
  ⟨0, 3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1101 + r :=
  ⟨0, 2, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1102 + r :=
  ⟨0, 3, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1103 + r :=
  ⟨1, 11, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1104 + r :=
  ⟨0, 11, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1105 + r :=
  ⟨1, 3, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1106 + r :=
  ⟨0, 3, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1107 + r :=
  ⟨0, 2, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1108 + r :=
  ⟨2, 7, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1109 + r :=
  ⟨1, 7, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1110 + r :=
  ⟨0, 7, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1111 + r :=
  ⟨1, 3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1112 + r :=
  ⟨0, 3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1113 + r :=
  ⟨0, 2, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1114 + r :=
  ⟨2, 5, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1115 + r :=
  ⟨1, 5, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1116 + r :=
  ⟨0, 5, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1117 + r :=
  ⟨1, 3, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1118 + r :=
  ⟨0, 3, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1119 + r :=
  ⟨2, 2, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1120 + r :=
  ⟨1, 2, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1121 + r :=
  ⟨0, 2, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1122 + r :=
  ⟨0, 5, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1123 + r :=
  ⟨1, 29, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1124 + r :=
  ⟨0, 29, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1125 + r :=
  ⟨1, 3, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1126 + r :=
  ⟨0, 3, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1127 + r :=
  ⟨0, 2, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1128 + r :=
  ⟨0, 5, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1129 + r :=
  ⟨1, 11, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1130 + r :=
  ⟨0, 11, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1131 + r :=
  ⟨1, 3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1132 + r :=
  ⟨0, 3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1133 + r :=
  ⟨0, 2, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1134 + r :=
  ⟨0, 5, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1135 + r :=
  ⟨1, 7, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1136 + r :=
  ⟨0, 7, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1137 + r :=
  ⟨1, 3, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1138 + r :=
  ⟨0, 3, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1139 + r :=
  ⟨1, 7, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1140 + r :=
  ⟨0, 7, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1141 + r :=
  ⟨1, 5, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1142 + r :=
  ⟨0, 5, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1143 + r :=
  ⟨3, 7, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1144 + r :=
  ⟨2, 7, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1145 + r :=
  ⟨1, 7, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1146 + r :=
  ⟨0, 7, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1147 + r :=
  ⟨1, 5, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1148 + r :=
  ⟨0, 5, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1149 + r :=
  ⟨3, 7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1150 + r :=
  ⟨2, 7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem of_range (n : ℕ) (hlo : 1001 ≤ n) (hN : n ≤ 1150) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n hlo (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  exact block_1126_1150 n h1126 hN h0

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1150 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1150 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1001 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1150
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
