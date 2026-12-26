import OMAReductions.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1 at m = 1201 (cases in [1052, 1201]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1052 : ∃ a b : ℕ, a + b = 1052 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1052 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ a b : ℕ, a + b = 1053 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1053 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ a b : ℕ, a + b = 1054 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1054 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ a b : ℕ, a + b = 1055 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1055 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ a b : ℕ, a + b = 1056 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1056 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ a b : ℕ, a + b = 1057 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1057 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ a b : ℕ, a + b = 1058 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1058 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ a b : ℕ, a + b = 1059 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1059 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1046, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ a b : ℕ, a + b = 1060 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1060 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ a b : ℕ, a + b = 1061 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1061 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ a b : ℕ, a + b = 1062 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1062 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ a b : ℕ, a + b = 1063 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1063 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ a b : ℕ, a + b = 1064 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1064 + 2 + 9 * b ^ 2).Prime :=
  ⟨43, 1021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ a b : ℕ, a + b = 1065 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1065 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ a b : ℕ, a + b = 1066 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1066 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ a b : ℕ, a + b = 1067 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1067 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ a b : ℕ, a + b = 1068 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1068 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1055, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ a b : ℕ, a + b = 1069 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1069 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1056, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ a b : ℕ, a + b = 1070 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1070 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ a b : ℕ, a + b = 1071 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1071 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 1016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ a b : ℕ, a + b = 1072 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1072 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ a b : ℕ, a + b = 1073 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1073 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 1040, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ a b : ℕ, a + b = 1074 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1074 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ a b : ℕ, a + b = 1075 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1075 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ a b : ℕ, a + b = 1076 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1076 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ a b : ℕ, a + b = 1077 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1077 + 2 + 9 * b ^ 2).Prime :=
  ⟨77, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ a b : ℕ, a + b = 1078 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1078 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ a b : ℕ, a + b = 1079 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1079 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 1004, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ a b : ℕ, a + b = 1080 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1080 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ a b : ℕ, a + b = 1081 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1081 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ a b : ℕ, a + b = 1082 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1082 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ a b : ℕ, a + b = 1083 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1083 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ a b : ℕ, a + b = 1084 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1084 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ a b : ℕ, a + b = 1085 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1085 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1084, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ a b : ℕ, a + b = 1086 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1086 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ a b : ℕ, a + b = 1087 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1087 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ a b : ℕ, a + b = 1088 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1088 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ a b : ℕ, a + b = 1089 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1089 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ a b : ℕ, a + b = 1090 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1090 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 1073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ a b : ℕ, a + b = 1091 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1091 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ a b : ℕ, a + b = 1092 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1092 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ a b : ℕ, a + b = 1093 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1093 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ a b : ℕ, a + b = 1094 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1094 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ a b : ℕ, a + b = 1095 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1095 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ a b : ℕ, a + b = 1096 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1096 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ a b : ℕ, a + b = 1097 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1097 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ a b : ℕ, a + b = 1098 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1098 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ a b : ℕ, a + b = 1099 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1099 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 1066, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ a b : ℕ, a + b = 1100 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1100 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ a b : ℕ, a + b = 1101 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1101 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1086, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ a b : ℕ, a + b = 1102 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1102 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ a b : ℕ, a + b = 1103 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1103 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1090, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ a b : ℕ, a + b = 1104 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1104 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ a b : ℕ, a + b = 1105 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1105 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ a b : ℕ, a + b = 1106 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1106 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ a b : ℕ, a + b = 1107 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1107 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 1080, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ a b : ℕ, a + b = 1108 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1108 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ a b : ℕ, a + b = 1109 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1109 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1106, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ a b : ℕ, a + b = 1110 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1110 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ a b : ℕ, a + b = 1111 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1111 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ a b : ℕ, a + b = 1112 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1112 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 1085, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ a b : ℕ, a + b = 1113 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1113 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ a b : ℕ, a + b = 1114 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1114 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ a b : ℕ, a + b = 1115 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1115 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ a b : ℕ, a + b = 1116 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1116 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ a b : ℕ, a + b = 1117 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1117 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ a b : ℕ, a + b = 1118 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1118 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ a b : ℕ, a + b = 1119 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1119 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ a b : ℕ, a + b = 1120 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1120 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ a b : ℕ, a + b = 1121 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1121 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ a b : ℕ, a + b = 1122 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1122 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ a b : ℕ, a + b = 1123 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1123 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ a b : ℕ, a + b = 1124 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1124 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ a b : ℕ, a + b = 1125 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1125 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ a b : ℕ, a + b = 1126 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1126 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ a b : ℕ, a + b = 1127 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1127 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1124, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ a b : ℕ, a + b = 1128 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1128 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ a b : ℕ, a + b = 1129 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1129 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ a b : ℕ, a + b = 1130 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1130 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ a b : ℕ, a + b = 1131 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1131 + 2 + 9 * b ^ 2).Prime :=
  ⟨63, 1068, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ a b : ℕ, a + b = 1132 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1132 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ a b : ℕ, a + b = 1133 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1133 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ a b : ℕ, a + b = 1134 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1134 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ a b : ℕ, a + b = 1135 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1135 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1134, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ a b : ℕ, a + b = 1136 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1136 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ a b : ℕ, a + b = 1137 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1137 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1124, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ a b : ℕ, a + b = 1138 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1138 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ a b : ℕ, a + b = 1139 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1139 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1126, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ a b : ℕ, a + b = 1140 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1140 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ a b : ℕ, a + b = 1141 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1141 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ a b : ℕ, a + b = 1142 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1142 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ a b : ℕ, a + b = 1143 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1143 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ a b : ℕ, a + b = 1144 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1144 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 1089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ a b : ℕ, a + b = 1145 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1145 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 1128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ a b : ℕ, a + b = 1146 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1146 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ a b : ℕ, a + b = 1147 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1147 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ a b : ℕ, a + b = 1148 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1148 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ a b : ℕ, a + b = 1149 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1149 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ a b : ℕ, a + b = 1150 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1150 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ a b : ℕ, a + b = 1151 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1151 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ a b : ℕ, a + b = 1152 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1152 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ a b : ℕ, a + b = 1153 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1153 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 1098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ a b : ℕ, a + b = 1154 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1154 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 1099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ a b : ℕ, a + b = 1155 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1155 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ a b : ℕ, a + b = 1156 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1156 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ a b : ℕ, a + b = 1157 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1157 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1154, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ a b : ℕ, a + b = 1158 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1158 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ a b : ℕ, a + b = 1159 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1159 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ a b : ℕ, a + b = 1160 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1160 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ a b : ℕ, a + b = 1161 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1161 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1154, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ a b : ℕ, a + b = 1162 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1162 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ a b : ℕ, a + b = 1163 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1163 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ a b : ℕ, a + b = 1164 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1164 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ a b : ℕ, a + b = 1165 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1165 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ a b : ℕ, a + b = 1166 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1166 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 1149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ a b : ℕ, a + b = 1167 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1167 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 1150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ a b : ℕ, a + b = 1168 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1168 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ a b : ℕ, a + b = 1169 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1169 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ a b : ℕ, a + b = 1170 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1170 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ a b : ℕ, a + b = 1171 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1171 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ a b : ℕ, a + b = 1172 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1172 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ a b : ℕ, a + b = 1173 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1173 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ a b : ℕ, a + b = 1174 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1174 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ a b : ℕ, a + b = 1175 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1175 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1162, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ a b : ℕ, a + b = 1176 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1176 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ a b : ℕ, a + b = 1177 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1177 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 1144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ a b : ℕ, a + b = 1178 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1178 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ a b : ℕ, a + b = 1179 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1179 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ a b : ℕ, a + b = 1180 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1180 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 1105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ a b : ℕ, a + b = 1181 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1181 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ a b : ℕ, a + b = 1182 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1182 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ a b : ℕ, a + b = 1183 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1183 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ a b : ℕ, a + b = 1184 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1184 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ a b : ℕ, a + b = 1185 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1185 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ a b : ℕ, a + b = 1186 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1186 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ a b : ℕ, a + b = 1187 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1187 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ a b : ℕ, a + b = 1188 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1188 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ a b : ℕ, a + b = 1189 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1189 + 2 + 9 * b ^ 2).Prime :=
  ⟨63, 1126, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ a b : ℕ, a + b = 1190 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1190 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ a b : ℕ, a + b = 1191 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1191 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ a b : ℕ, a + b = 1192 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1192 + 2 + 9 * b ^ 2).Prime :=
  ⟨77, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ a b : ℕ, a + b = 1193 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1193 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1190, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ a b : ℕ, a + b = 1194 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1194 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ a b : ℕ, a + b = 1195 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1195 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 1178, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ a b : ℕ, a + b = 1196 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1196 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ a b : ℕ, a + b = 1197 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1197 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1190, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ a b : ℕ, a + b = 1198 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1198 + 2 + 9 * b ^ 2).Prime :=
  ⟨43, 1155, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ a b : ℕ, a + b = 1199 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1199 + 2 + 9 * b ^ 2).Prime :=
  ⟨293, 906, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ a b : ℕ, a + b = 1200 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1200 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ a b : ℕ, a + b = 1201 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1201 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 1174, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1052_1076 (m : ℕ) (hlo : 1052 ≤ m) (hhi : m ≤ 1076) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_1076
private theorem block_1077_1101 (m : ℕ) (hlo : 1077 ≤ m) (hhi : m ≤ 1101) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_1101
private theorem block_1102_1126 (m : ℕ) (hlo : 1102 ≤ m) (hhi : m ≤ 1126) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_1126
private theorem block_1127_1151 (m : ℕ) (hlo : 1127 ≤ m) (hhi : m ≤ 1151) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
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
  · exact exists_1151
private theorem block_1152_1176 (m : ℕ) (hlo : 1152 ≤ m) (hhi : m ≤ 1176) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
  · exact exists_1176
private theorem block_1177_1201 (m : ℕ) (hlo : 1177 ≤ m) (hhi : m ≤ 1201) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201

private theorem of_range (m : ℕ) (hlo : 1052 ≤ m) (hN : m ≤ 1201) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  rcases Nat.lt_or_ge m 1077 with h1077 | h1077
  · exact block_1052_1076 m hlo (Nat.lt_succ_iff.mp h1077)
  rcases Nat.lt_or_ge m 1102 with h1102 | h1102
  · exact block_1077_1101 m h1077 (Nat.lt_succ_iff.mp h1102)
  rcases Nat.lt_or_ge m 1127 with h1127 | h1127
  · exact block_1102_1126 m h1102 (Nat.lt_succ_iff.mp h1127)
  rcases Nat.lt_or_ge m 1152 with h1152 | h1152
  · exact block_1127_1151 m h1127 (Nat.lt_succ_iff.mp h1152)
  rcases Nat.lt_or_ge m 1177 with h1177 | h1177
  · exact block_1152_1176 m h1152 (Nat.lt_succ_iff.mp h1177)
  exact block_1177_1201 m h1177 hN

def H1 : Prop := ∀ m : ℕ, 1051 < m → m ≤ 1201 → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

def H2 : Prop := ∀ m : ℕ, 1201 < m → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 1052 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 1201
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
