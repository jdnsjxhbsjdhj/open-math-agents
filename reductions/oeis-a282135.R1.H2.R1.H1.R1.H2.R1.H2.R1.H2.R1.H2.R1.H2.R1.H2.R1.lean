import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1201 (cases in [1052, 1201]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1052 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1052 :=
  ⟨2, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1053 :=
  ⟨1, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1054 :=
  ⟨1, 1052, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1055 :=
  ⟨1, 1053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1056 :=
  ⟨1, 1054, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1057 :=
  ⟨2, 1054, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1058 :=
  ⟨3, 1054, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1059 :=
  ⟨5, 1053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1060 :=
  ⟨1, 1058, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1061 :=
  ⟨1, 1059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1062 :=
  ⟨2, 1059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1063 :=
  ⟨3, 1059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1064 :=
  ⟨5, 1058, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1065 :=
  ⟨5, 1059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1066 :=
  ⟨1, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1067 :=
  ⟨2, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1068 :=
  ⟨3, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1069 :=
  ⟨10, 1058, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1070 :=
  ⟨5, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1071 :=
  ⟨6, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1072 :=
  ⟨7, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1073 :=
  ⟨13, 1059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1074 :=
  ⟨21, 1052, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1075 :=
  ⟨10, 1064, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1076 :=
  ⟨1, 1074, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1077 :=
  ⟨2, 1074, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1078 :=
  ⟨3, 1074, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1079 :=
  ⟨25, 1053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1080 :=
  ⟨1, 1078, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1081 :=
  ⟨2, 1078, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1082 :=
  ⟨3, 1078, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1083 :=
  ⟨1, 1081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1084 :=
  ⟨2, 1081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1085 :=
  ⟨3, 1081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1086 :=
  ⟨7, 1078, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1087 :=
  ⟨5, 1081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1088 :=
  ⟨1, 1086, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1089 :=
  ⟨2, 1086, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1090 :=
  ⟨3, 1086, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1091 :=
  ⟨12, 1078, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1092 :=
  ⟨5, 1086, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1093 :=
  ⟨1, 1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1094 :=
  ⟨2, 1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1095 :=
  ⟨1, 1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1096 :=
  ⟨1, 1094, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1097 :=
  ⟨2, 1094, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1098 :=
  ⟨1, 1096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1099 :=
  ⟨2, 1096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1100 :=
  ⟨3, 1096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1101 :=
  ⟨1, 1099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1102 :=
  ⟨2, 1099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1103 :=
  ⟨3, 1099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1104 :=
  ⟨7, 1096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1105 :=
  ⟨5, 1099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1106 :=
  ⟨6, 1099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1107 :=
  ⟨7, 1099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1108 :=
  ⟨11, 1096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1109 :=
  ⟨12, 1096, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1110 :=
  ⟨1, 1108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1111 :=
  ⟨1, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1112 :=
  ⟨2, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1113 :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1114 :=
  ⟨5, 1108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1115 :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1116 :=
  ⟨1, 1114, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1117 :=
  ⟨2, 1114, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1118 :=
  ⟨1, 1116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1119 :=
  ⟨2, 1116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1120 :=
  ⟨3, 1116, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1121 :=
  ⟨1, 1119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1122 :=
  ⟨2, 1119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1123 :=
  ⟨3, 1119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1124 :=
  ⟨1, 1122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1125 :=
  ⟨2, 1122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1126 :=
  ⟨3, 1122, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1127 :=
  ⟨7, 1119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1128 :=
  ⟨1, 1126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1129 :=
  ⟨2, 1126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1130 :=
  ⟨3, 1126, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1131 :=
  ⟨1, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1132 :=
  ⟨2, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1133 :=
  ⟨1, 1131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1134 :=
  ⟨2, 1131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1135 :=
  ⟨1, 1133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1136 :=
  ⟨2, 1133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1137 :=
  ⟨3, 1133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1138 :=
  ⟨6, 1131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1139 :=
  ⟨1, 1137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1140 :=
  ⟨1, 1138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1141 :=
  ⟨2, 1138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1142 :=
  ⟨3, 1138, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1143 :=
  ⟨5, 1137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1144 :=
  ⟨1, 1142, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1145 :=
  ⟨1, 1143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1146 :=
  ⟨1, 1144, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1147 :=
  ⟨2, 1144, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1148 :=
  ⟨3, 1144, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1149 :=
  ⟨5, 1143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1150 :=
  ⟨5, 1144, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1151 :=
  ⟨1, 1149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1152 :=
  ⟨2, 1149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1153 :=
  ⟨1, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1154 :=
  ⟨1, 1152, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1155 :=
  ⟨2, 1152, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1156 :=
  ⟨3, 1152, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1157 :=
  ⟨5, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1158 :=
  ⟨5, 1152, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1159 :=
  ⟨1, 1157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1160 :=
  ⟨2, 1157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1161 :=
  ⟨1, 1159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1162 :=
  ⟨2, 1159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1163 :=
  ⟨1, 1161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1164 :=
  ⟨1, 1162, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1165 :=
  ⟨1, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1166 :=
  ⟨2, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1167 :=
  ⟨3, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1168 :=
  ⟨1, 1166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1169 :=
  ⟨2, 1166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1170 :=
  ⟨1, 1168, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1171 :=
  ⟨1, 1169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1172 :=
  ⟨2, 1169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1173 :=
  ⟨3, 1169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1174 :=
  ⟨5, 1168, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1175 :=
  ⟨1, 1173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1176 :=
  ⟨2, 1173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1177 :=
  ⟨3, 1173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1178 :=
  ⟨11, 1166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1179 :=
  ⟨5, 1173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1180 :=
  ⟨6, 1173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1181 :=
  ⟨1, 1179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1182 :=
  ⟨2, 1179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1183 :=
  ⟨3, 1179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1184 :=
  ⟨10, 1173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1185 :=
  ⟨1, 1183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1186 :=
  ⟨1, 1184, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1187 :=
  ⟨2, 1184, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1188 :=
  ⟨1, 1186, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1189 :=
  ⟨1, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1190 :=
  ⟨2, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1191 :=
  ⟨3, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1192 :=
  ⟨5, 1186, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1193 :=
  ⟨1, 1191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1194 :=
  ⟨2, 1191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1195 :=
  ⟨3, 1191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1196 :=
  ⟨11, 1184, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1197 :=
  ⟨5, 1191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1198 :=
  ⟨6, 1191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1199 :=
  ⟨1, 1197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1200 :=
  ⟨1, 1198, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1201 :=
  ⟨2, 1198, by norm_num, by norm_num, by norm_num⟩

private theorem block_1052_1076 (k : ℕ) (hlo : 1052 ≤ k) (hhi : k ≤ 1076) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_1077_1101 (k : ℕ) (hlo : 1077 ≤ k) (hhi : k ≤ 1101) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_1102_1126 (k : ℕ) (hlo : 1102 ≤ k) (hhi : k ≤ 1126) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_1127_1151 (k : ℕ) (hlo : 1127 ≤ k) (hhi : k ≤ 1151) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_1152_1176 (k : ℕ) (hlo : 1152 ≤ k) (hhi : k ≤ 1176) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
private theorem block_1177_1201 (k : ℕ) (hlo : 1177 ≤ k) (hhi : k ≤ 1201) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 1052 ≤ k) (hN : k ≤ 1201) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 1077 with h1077 | h1077
  · exact block_1052_1076 k hlo (Nat.lt_succ_iff.mp h1077)
  rcases Nat.lt_or_ge k 1102 with h1102 | h1102
  · exact block_1077_1101 k h1077 (Nat.lt_succ_iff.mp h1102)
  rcases Nat.lt_or_ge k 1127 with h1127 | h1127
  · exact block_1102_1126 k h1102 (Nat.lt_succ_iff.mp h1127)
  rcases Nat.lt_or_ge k 1152 with h1152 | h1152
  · exact block_1127_1151 k h1127 (Nat.lt_succ_iff.mp h1152)
  rcases Nat.lt_or_ge k 1177 with h1177 | h1177
  · exact block_1152_1176 k h1152 (Nat.lt_succ_iff.mp h1177)
  exact block_1177_1201 k h1177 hN

def H1 : Prop := ∀ k : ℕ, 1051 < k → k ≤ 1201 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 1201 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1052 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1201
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
