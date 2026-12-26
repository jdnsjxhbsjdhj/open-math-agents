import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1203 (cases in [1054, 1203]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1054 (he : Even 1054) : ∃ p : ℕ, p.Prime ∧ p ≤ 1054 ∧ (1054 - p) ^ 2 < 4 * 1054 :=
  ⟨1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : Even 1055) : ∃ p : ℕ, p.Prime ∧ p ≤ 1055 ∧ (1055 - p) ^ 2 < 4 * 1055 :=
  by exact absurd he (by decide)
private theorem exists_1056 (he : Even 1056) : ∃ p : ℕ, p.Prime ∧ p ≤ 1056 ∧ (1056 - p) ^ 2 < 4 * 1056 :=
  ⟨1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (he : Even 1057) : ∃ p : ℕ, p.Prime ∧ p ≤ 1057 ∧ (1057 - p) ^ 2 < 4 * 1057 :=
  by exact absurd he (by decide)
private theorem exists_1058 (he : Even 1058) : ∃ p : ℕ, p.Prime ∧ p ≤ 1058 ∧ (1058 - p) ^ 2 < 4 * 1058 :=
  ⟨1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : Even 1059) : ∃ p : ℕ, p.Prime ∧ p ≤ 1059 ∧ (1059 - p) ^ 2 < 4 * 1059 :=
  by exact absurd he (by decide)
private theorem exists_1060 (he : Even 1060) : ∃ p : ℕ, p.Prime ∧ p ≤ 1060 ∧ (1060 - p) ^ 2 < 4 * 1060 :=
  ⟨1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : Even 1061) : ∃ p : ℕ, p.Prime ∧ p ≤ 1061 ∧ (1061 - p) ^ 2 < 4 * 1061 :=
  by exact absurd he (by decide)
private theorem exists_1062 (he : Even 1062) : ∃ p : ℕ, p.Prime ∧ p ≤ 1062 ∧ (1062 - p) ^ 2 < 4 * 1062 :=
  ⟨1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : Even 1063) : ∃ p : ℕ, p.Prime ∧ p ≤ 1063 ∧ (1063 - p) ^ 2 < 4 * 1063 :=
  by exact absurd he (by decide)
private theorem exists_1064 (he : Even 1064) : ∃ p : ℕ, p.Prime ∧ p ≤ 1064 ∧ (1064 - p) ^ 2 < 4 * 1064 :=
  ⟨1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (he : Even 1065) : ∃ p : ℕ, p.Prime ∧ p ≤ 1065 ∧ (1065 - p) ^ 2 < 4 * 1065 :=
  by exact absurd he (by decide)
private theorem exists_1066 (he : Even 1066) : ∃ p : ℕ, p.Prime ∧ p ≤ 1066 ∧ (1066 - p) ^ 2 < 4 * 1066 :=
  ⟨1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (he : Even 1067) : ∃ p : ℕ, p.Prime ∧ p ≤ 1067 ∧ (1067 - p) ^ 2 < 4 * 1067 :=
  by exact absurd he (by decide)
private theorem exists_1068 (he : Even 1068) : ∃ p : ℕ, p.Prime ∧ p ≤ 1068 ∧ (1068 - p) ^ 2 < 4 * 1068 :=
  ⟨1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (he : Even 1069) : ∃ p : ℕ, p.Prime ∧ p ≤ 1069 ∧ (1069 - p) ^ 2 < 4 * 1069 :=
  by exact absurd he (by decide)
private theorem exists_1070 (he : Even 1070) : ∃ p : ℕ, p.Prime ∧ p ≤ 1070 ∧ (1070 - p) ^ 2 < 4 * 1070 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (he : Even 1071) : ∃ p : ℕ, p.Prime ∧ p ≤ 1071 ∧ (1071 - p) ^ 2 < 4 * 1071 :=
  by exact absurd he (by decide)
private theorem exists_1072 (he : Even 1072) : ∃ p : ℕ, p.Prime ∧ p ≤ 1072 ∧ (1072 - p) ^ 2 < 4 * 1072 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (he : Even 1073) : ∃ p : ℕ, p.Prime ∧ p ≤ 1073 ∧ (1073 - p) ^ 2 < 4 * 1073 :=
  by exact absurd he (by decide)
private theorem exists_1074 (he : Even 1074) : ∃ p : ℕ, p.Prime ∧ p ≤ 1074 ∧ (1074 - p) ^ 2 < 4 * 1074 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : Even 1075) : ∃ p : ℕ, p.Prime ∧ p ≤ 1075 ∧ (1075 - p) ^ 2 < 4 * 1075 :=
  by exact absurd he (by decide)
private theorem exists_1076 (he : Even 1076) : ∃ p : ℕ, p.Prime ∧ p ≤ 1076 ∧ (1076 - p) ^ 2 < 4 * 1076 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (he : Even 1077) : ∃ p : ℕ, p.Prime ∧ p ≤ 1077 ∧ (1077 - p) ^ 2 < 4 * 1077 :=
  by exact absurd he (by decide)
private theorem exists_1078 (he : Even 1078) : ∃ p : ℕ, p.Prime ∧ p ≤ 1078 ∧ (1078 - p) ^ 2 < 4 * 1078 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : Even 1079) : ∃ p : ℕ, p.Prime ∧ p ≤ 1079 ∧ (1079 - p) ^ 2 < 4 * 1079 :=
  by exact absurd he (by decide)
private theorem exists_1080 (he : Even 1080) : ∃ p : ℕ, p.Prime ∧ p ≤ 1080 ∧ (1080 - p) ^ 2 < 4 * 1080 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (he : Even 1081) : ∃ p : ℕ, p.Prime ∧ p ≤ 1081 ∧ (1081 - p) ^ 2 < 4 * 1081 :=
  by exact absurd he (by decide)
private theorem exists_1082 (he : Even 1082) : ∃ p : ℕ, p.Prime ∧ p ≤ 1082 ∧ (1082 - p) ^ 2 < 4 * 1082 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : Even 1083) : ∃ p : ℕ, p.Prime ∧ p ≤ 1083 ∧ (1083 - p) ^ 2 < 4 * 1083 :=
  by exact absurd he (by decide)
private theorem exists_1084 (he : Even 1084) : ∃ p : ℕ, p.Prime ∧ p ≤ 1084 ∧ (1084 - p) ^ 2 < 4 * 1084 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : Even 1085) : ∃ p : ℕ, p.Prime ∧ p ≤ 1085 ∧ (1085 - p) ^ 2 < 4 * 1085 :=
  by exact absurd he (by decide)
private theorem exists_1086 (he : Even 1086) : ∃ p : ℕ, p.Prime ∧ p ≤ 1086 ∧ (1086 - p) ^ 2 < 4 * 1086 :=
  ⟨1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : Even 1087) : ∃ p : ℕ, p.Prime ∧ p ≤ 1087 ∧ (1087 - p) ^ 2 < 4 * 1087 :=
  by exact absurd he (by decide)
private theorem exists_1088 (he : Even 1088) : ∃ p : ℕ, p.Prime ∧ p ≤ 1088 ∧ (1088 - p) ^ 2 < 4 * 1088 :=
  ⟨1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : Even 1089) : ∃ p : ℕ, p.Prime ∧ p ≤ 1089 ∧ (1089 - p) ^ 2 < 4 * 1089 :=
  by exact absurd he (by decide)
private theorem exists_1090 (he : Even 1090) : ∃ p : ℕ, p.Prime ∧ p ≤ 1090 ∧ (1090 - p) ^ 2 < 4 * 1090 :=
  ⟨1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (he : Even 1091) : ∃ p : ℕ, p.Prime ∧ p ≤ 1091 ∧ (1091 - p) ^ 2 < 4 * 1091 :=
  by exact absurd he (by decide)
private theorem exists_1092 (he : Even 1092) : ∃ p : ℕ, p.Prime ∧ p ≤ 1092 ∧ (1092 - p) ^ 2 < 4 * 1092 :=
  ⟨1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : Even 1093) : ∃ p : ℕ, p.Prime ∧ p ≤ 1093 ∧ (1093 - p) ^ 2 < 4 * 1093 :=
  by exact absurd he (by decide)
private theorem exists_1094 (he : Even 1094) : ∃ p : ℕ, p.Prime ∧ p ≤ 1094 ∧ (1094 - p) ^ 2 < 4 * 1094 :=
  ⟨1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : Even 1095) : ∃ p : ℕ, p.Prime ∧ p ≤ 1095 ∧ (1095 - p) ^ 2 < 4 * 1095 :=
  by exact absurd he (by decide)
private theorem exists_1096 (he : Even 1096) : ∃ p : ℕ, p.Prime ∧ p ≤ 1096 ∧ (1096 - p) ^ 2 < 4 * 1096 :=
  ⟨1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : Even 1097) : ∃ p : ℕ, p.Prime ∧ p ≤ 1097 ∧ (1097 - p) ^ 2 < 4 * 1097 :=
  by exact absurd he (by decide)
private theorem exists_1098 (he : Even 1098) : ∃ p : ℕ, p.Prime ∧ p ≤ 1098 ∧ (1098 - p) ^ 2 < 4 * 1098 :=
  ⟨1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : Even 1099) : ∃ p : ℕ, p.Prime ∧ p ≤ 1099 ∧ (1099 - p) ^ 2 < 4 * 1099 :=
  by exact absurd he (by decide)
private theorem exists_1100 (he : Even 1100) : ∃ p : ℕ, p.Prime ∧ p ≤ 1100 ∧ (1100 - p) ^ 2 < 4 * 1100 :=
  ⟨1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (he : Even 1101) : ∃ p : ℕ, p.Prime ∧ p ≤ 1101 ∧ (1101 - p) ^ 2 < 4 * 1101 :=
  by exact absurd he (by decide)
private theorem exists_1102 (he : Even 1102) : ∃ p : ℕ, p.Prime ∧ p ≤ 1102 ∧ (1102 - p) ^ 2 < 4 * 1102 :=
  ⟨1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (he : Even 1103) : ∃ p : ℕ, p.Prime ∧ p ≤ 1103 ∧ (1103 - p) ^ 2 < 4 * 1103 :=
  by exact absurd he (by decide)
private theorem exists_1104 (he : Even 1104) : ∃ p : ℕ, p.Prime ∧ p ≤ 1104 ∧ (1104 - p) ^ 2 < 4 * 1104 :=
  ⟨1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (he : Even 1105) : ∃ p : ℕ, p.Prime ∧ p ≤ 1105 ∧ (1105 - p) ^ 2 < 4 * 1105 :=
  by exact absurd he (by decide)
private theorem exists_1106 (he : Even 1106) : ∃ p : ℕ, p.Prime ∧ p ≤ 1106 ∧ (1106 - p) ^ 2 < 4 * 1106 :=
  ⟨1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (he : Even 1107) : ∃ p : ℕ, p.Prime ∧ p ≤ 1107 ∧ (1107 - p) ^ 2 < 4 * 1107 :=
  by exact absurd he (by decide)
private theorem exists_1108 (he : Even 1108) : ∃ p : ℕ, p.Prime ∧ p ≤ 1108 ∧ (1108 - p) ^ 2 < 4 * 1108 :=
  ⟨1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (he : Even 1109) : ∃ p : ℕ, p.Prime ∧ p ≤ 1109 ∧ (1109 - p) ^ 2 < 4 * 1109 :=
  by exact absurd he (by decide)
private theorem exists_1110 (he : Even 1110) : ∃ p : ℕ, p.Prime ∧ p ≤ 1110 ∧ (1110 - p) ^ 2 < 4 * 1110 :=
  ⟨1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (he : Even 1111) : ∃ p : ℕ, p.Prime ∧ p ≤ 1111 ∧ (1111 - p) ^ 2 < 4 * 1111 :=
  by exact absurd he (by decide)
private theorem exists_1112 (he : Even 1112) : ∃ p : ℕ, p.Prime ∧ p ≤ 1112 ∧ (1112 - p) ^ 2 < 4 * 1112 :=
  ⟨1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (he : Even 1113) : ∃ p : ℕ, p.Prime ∧ p ≤ 1113 ∧ (1113 - p) ^ 2 < 4 * 1113 :=
  by exact absurd he (by decide)
private theorem exists_1114 (he : Even 1114) : ∃ p : ℕ, p.Prime ∧ p ≤ 1114 ∧ (1114 - p) ^ 2 < 4 * 1114 :=
  ⟨1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (he : Even 1115) : ∃ p : ℕ, p.Prime ∧ p ≤ 1115 ∧ (1115 - p) ^ 2 < 4 * 1115 :=
  by exact absurd he (by decide)
private theorem exists_1116 (he : Even 1116) : ∃ p : ℕ, p.Prime ∧ p ≤ 1116 ∧ (1116 - p) ^ 2 < 4 * 1116 :=
  ⟨1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (he : Even 1117) : ∃ p : ℕ, p.Prime ∧ p ≤ 1117 ∧ (1117 - p) ^ 2 < 4 * 1117 :=
  by exact absurd he (by decide)
private theorem exists_1118 (he : Even 1118) : ∃ p : ℕ, p.Prime ∧ p ≤ 1118 ∧ (1118 - p) ^ 2 < 4 * 1118 :=
  ⟨1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (he : Even 1119) : ∃ p : ℕ, p.Prime ∧ p ≤ 1119 ∧ (1119 - p) ^ 2 < 4 * 1119 :=
  by exact absurd he (by decide)
private theorem exists_1120 (he : Even 1120) : ∃ p : ℕ, p.Prime ∧ p ≤ 1120 ∧ (1120 - p) ^ 2 < 4 * 1120 :=
  ⟨1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (he : Even 1121) : ∃ p : ℕ, p.Prime ∧ p ≤ 1121 ∧ (1121 - p) ^ 2 < 4 * 1121 :=
  by exact absurd he (by decide)
private theorem exists_1122 (he : Even 1122) : ∃ p : ℕ, p.Prime ∧ p ≤ 1122 ∧ (1122 - p) ^ 2 < 4 * 1122 :=
  ⟨1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (he : Even 1123) : ∃ p : ℕ, p.Prime ∧ p ≤ 1123 ∧ (1123 - p) ^ 2 < 4 * 1123 :=
  by exact absurd he (by decide)
private theorem exists_1124 (he : Even 1124) : ∃ p : ℕ, p.Prime ∧ p ≤ 1124 ∧ (1124 - p) ^ 2 < 4 * 1124 :=
  ⟨1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (he : Even 1125) : ∃ p : ℕ, p.Prime ∧ p ≤ 1125 ∧ (1125 - p) ^ 2 < 4 * 1125 :=
  by exact absurd he (by decide)
private theorem exists_1126 (he : Even 1126) : ∃ p : ℕ, p.Prime ∧ p ≤ 1126 ∧ (1126 - p) ^ 2 < 4 * 1126 :=
  ⟨1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (he : Even 1127) : ∃ p : ℕ, p.Prime ∧ p ≤ 1127 ∧ (1127 - p) ^ 2 < 4 * 1127 :=
  by exact absurd he (by decide)
private theorem exists_1128 (he : Even 1128) : ∃ p : ℕ, p.Prime ∧ p ≤ 1128 ∧ (1128 - p) ^ 2 < 4 * 1128 :=
  ⟨1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (he : Even 1129) : ∃ p : ℕ, p.Prime ∧ p ≤ 1129 ∧ (1129 - p) ^ 2 < 4 * 1129 :=
  by exact absurd he (by decide)
private theorem exists_1130 (he : Even 1130) : ∃ p : ℕ, p.Prime ∧ p ≤ 1130 ∧ (1130 - p) ^ 2 < 4 * 1130 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (he : Even 1131) : ∃ p : ℕ, p.Prime ∧ p ≤ 1131 ∧ (1131 - p) ^ 2 < 4 * 1131 :=
  by exact absurd he (by decide)
private theorem exists_1132 (he : Even 1132) : ∃ p : ℕ, p.Prime ∧ p ≤ 1132 ∧ (1132 - p) ^ 2 < 4 * 1132 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (he : Even 1133) : ∃ p : ℕ, p.Prime ∧ p ≤ 1133 ∧ (1133 - p) ^ 2 < 4 * 1133 :=
  by exact absurd he (by decide)
private theorem exists_1134 (he : Even 1134) : ∃ p : ℕ, p.Prime ∧ p ≤ 1134 ∧ (1134 - p) ^ 2 < 4 * 1134 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (he : Even 1135) : ∃ p : ℕ, p.Prime ∧ p ≤ 1135 ∧ (1135 - p) ^ 2 < 4 * 1135 :=
  by exact absurd he (by decide)
private theorem exists_1136 (he : Even 1136) : ∃ p : ℕ, p.Prime ∧ p ≤ 1136 ∧ (1136 - p) ^ 2 < 4 * 1136 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (he : Even 1137) : ∃ p : ℕ, p.Prime ∧ p ≤ 1137 ∧ (1137 - p) ^ 2 < 4 * 1137 :=
  by exact absurd he (by decide)
private theorem exists_1138 (he : Even 1138) : ∃ p : ℕ, p.Prime ∧ p ≤ 1138 ∧ (1138 - p) ^ 2 < 4 * 1138 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (he : Even 1139) : ∃ p : ℕ, p.Prime ∧ p ≤ 1139 ∧ (1139 - p) ^ 2 < 4 * 1139 :=
  by exact absurd he (by decide)
private theorem exists_1140 (he : Even 1140) : ∃ p : ℕ, p.Prime ∧ p ≤ 1140 ∧ (1140 - p) ^ 2 < 4 * 1140 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (he : Even 1141) : ∃ p : ℕ, p.Prime ∧ p ≤ 1141 ∧ (1141 - p) ^ 2 < 4 * 1141 :=
  by exact absurd he (by decide)
private theorem exists_1142 (he : Even 1142) : ∃ p : ℕ, p.Prime ∧ p ≤ 1142 ∧ (1142 - p) ^ 2 < 4 * 1142 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (he : Even 1143) : ∃ p : ℕ, p.Prime ∧ p ≤ 1143 ∧ (1143 - p) ^ 2 < 4 * 1143 :=
  by exact absurd he (by decide)
private theorem exists_1144 (he : Even 1144) : ∃ p : ℕ, p.Prime ∧ p ≤ 1144 ∧ (1144 - p) ^ 2 < 4 * 1144 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (he : Even 1145) : ∃ p : ℕ, p.Prime ∧ p ≤ 1145 ∧ (1145 - p) ^ 2 < 4 * 1145 :=
  by exact absurd he (by decide)
private theorem exists_1146 (he : Even 1146) : ∃ p : ℕ, p.Prime ∧ p ≤ 1146 ∧ (1146 - p) ^ 2 < 4 * 1146 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (he : Even 1147) : ∃ p : ℕ, p.Prime ∧ p ≤ 1147 ∧ (1147 - p) ^ 2 < 4 * 1147 :=
  by exact absurd he (by decide)
private theorem exists_1148 (he : Even 1148) : ∃ p : ℕ, p.Prime ∧ p ≤ 1148 ∧ (1148 - p) ^ 2 < 4 * 1148 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (he : Even 1149) : ∃ p : ℕ, p.Prime ∧ p ≤ 1149 ∧ (1149 - p) ^ 2 < 4 * 1149 :=
  by exact absurd he (by decide)
private theorem exists_1150 (he : Even 1150) : ∃ p : ℕ, p.Prime ∧ p ≤ 1150 ∧ (1150 - p) ^ 2 < 4 * 1150 :=
  ⟨1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (he : Even 1151) : ∃ p : ℕ, p.Prime ∧ p ≤ 1151 ∧ (1151 - p) ^ 2 < 4 * 1151 :=
  by exact absurd he (by decide)
private theorem exists_1152 (he : Even 1152) : ∃ p : ℕ, p.Prime ∧ p ≤ 1152 ∧ (1152 - p) ^ 2 < 4 * 1152 :=
  ⟨1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (he : Even 1153) : ∃ p : ℕ, p.Prime ∧ p ≤ 1153 ∧ (1153 - p) ^ 2 < 4 * 1153 :=
  by exact absurd he (by decide)
private theorem exists_1154 (he : Even 1154) : ∃ p : ℕ, p.Prime ∧ p ≤ 1154 ∧ (1154 - p) ^ 2 < 4 * 1154 :=
  ⟨1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (he : Even 1155) : ∃ p : ℕ, p.Prime ∧ p ≤ 1155 ∧ (1155 - p) ^ 2 < 4 * 1155 :=
  by exact absurd he (by decide)
private theorem exists_1156 (he : Even 1156) : ∃ p : ℕ, p.Prime ∧ p ≤ 1156 ∧ (1156 - p) ^ 2 < 4 * 1156 :=
  ⟨1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (he : Even 1157) : ∃ p : ℕ, p.Prime ∧ p ≤ 1157 ∧ (1157 - p) ^ 2 < 4 * 1157 :=
  by exact absurd he (by decide)
private theorem exists_1158 (he : Even 1158) : ∃ p : ℕ, p.Prime ∧ p ≤ 1158 ∧ (1158 - p) ^ 2 < 4 * 1158 :=
  ⟨1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (he : Even 1159) : ∃ p : ℕ, p.Prime ∧ p ≤ 1159 ∧ (1159 - p) ^ 2 < 4 * 1159 :=
  by exact absurd he (by decide)
private theorem exists_1160 (he : Even 1160) : ∃ p : ℕ, p.Prime ∧ p ≤ 1160 ∧ (1160 - p) ^ 2 < 4 * 1160 :=
  ⟨1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (he : Even 1161) : ∃ p : ℕ, p.Prime ∧ p ≤ 1161 ∧ (1161 - p) ^ 2 < 4 * 1161 :=
  by exact absurd he (by decide)
private theorem exists_1162 (he : Even 1162) : ∃ p : ℕ, p.Prime ∧ p ≤ 1162 ∧ (1162 - p) ^ 2 < 4 * 1162 :=
  ⟨1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (he : Even 1163) : ∃ p : ℕ, p.Prime ∧ p ≤ 1163 ∧ (1163 - p) ^ 2 < 4 * 1163 :=
  by exact absurd he (by decide)
private theorem exists_1164 (he : Even 1164) : ∃ p : ℕ, p.Prime ∧ p ≤ 1164 ∧ (1164 - p) ^ 2 < 4 * 1164 :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (he : Even 1165) : ∃ p : ℕ, p.Prime ∧ p ≤ 1165 ∧ (1165 - p) ^ 2 < 4 * 1165 :=
  by exact absurd he (by decide)
private theorem exists_1166 (he : Even 1166) : ∃ p : ℕ, p.Prime ∧ p ≤ 1166 ∧ (1166 - p) ^ 2 < 4 * 1166 :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (he : Even 1167) : ∃ p : ℕ, p.Prime ∧ p ≤ 1167 ∧ (1167 - p) ^ 2 < 4 * 1167 :=
  by exact absurd he (by decide)
private theorem exists_1168 (he : Even 1168) : ∃ p : ℕ, p.Prime ∧ p ≤ 1168 ∧ (1168 - p) ^ 2 < 4 * 1168 :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (he : Even 1169) : ∃ p : ℕ, p.Prime ∧ p ≤ 1169 ∧ (1169 - p) ^ 2 < 4 * 1169 :=
  by exact absurd he (by decide)
private theorem exists_1170 (he : Even 1170) : ∃ p : ℕ, p.Prime ∧ p ≤ 1170 ∧ (1170 - p) ^ 2 < 4 * 1170 :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (he : Even 1171) : ∃ p : ℕ, p.Prime ∧ p ≤ 1171 ∧ (1171 - p) ^ 2 < 4 * 1171 :=
  by exact absurd he (by decide)
private theorem exists_1172 (he : Even 1172) : ∃ p : ℕ, p.Prime ∧ p ≤ 1172 ∧ (1172 - p) ^ 2 < 4 * 1172 :=
  ⟨1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (he : Even 1173) : ∃ p : ℕ, p.Prime ∧ p ≤ 1173 ∧ (1173 - p) ^ 2 < 4 * 1173 :=
  by exact absurd he (by decide)
private theorem exists_1174 (he : Even 1174) : ∃ p : ℕ, p.Prime ∧ p ≤ 1174 ∧ (1174 - p) ^ 2 < 4 * 1174 :=
  ⟨1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (he : Even 1175) : ∃ p : ℕ, p.Prime ∧ p ≤ 1175 ∧ (1175 - p) ^ 2 < 4 * 1175 :=
  by exact absurd he (by decide)
private theorem exists_1176 (he : Even 1176) : ∃ p : ℕ, p.Prime ∧ p ≤ 1176 ∧ (1176 - p) ^ 2 < 4 * 1176 :=
  ⟨1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (he : Even 1177) : ∃ p : ℕ, p.Prime ∧ p ≤ 1177 ∧ (1177 - p) ^ 2 < 4 * 1177 :=
  by exact absurd he (by decide)
private theorem exists_1178 (he : Even 1178) : ∃ p : ℕ, p.Prime ∧ p ≤ 1178 ∧ (1178 - p) ^ 2 < 4 * 1178 :=
  ⟨1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (he : Even 1179) : ∃ p : ℕ, p.Prime ∧ p ≤ 1179 ∧ (1179 - p) ^ 2 < 4 * 1179 :=
  by exact absurd he (by decide)
private theorem exists_1180 (he : Even 1180) : ∃ p : ℕ, p.Prime ∧ p ≤ 1180 ∧ (1180 - p) ^ 2 < 4 * 1180 :=
  ⟨1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (he : Even 1181) : ∃ p : ℕ, p.Prime ∧ p ≤ 1181 ∧ (1181 - p) ^ 2 < 4 * 1181 :=
  by exact absurd he (by decide)
private theorem exists_1182 (he : Even 1182) : ∃ p : ℕ, p.Prime ∧ p ≤ 1182 ∧ (1182 - p) ^ 2 < 4 * 1182 :=
  ⟨1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (he : Even 1183) : ∃ p : ℕ, p.Prime ∧ p ≤ 1183 ∧ (1183 - p) ^ 2 < 4 * 1183 :=
  by exact absurd he (by decide)
private theorem exists_1184 (he : Even 1184) : ∃ p : ℕ, p.Prime ∧ p ≤ 1184 ∧ (1184 - p) ^ 2 < 4 * 1184 :=
  ⟨1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (he : Even 1185) : ∃ p : ℕ, p.Prime ∧ p ≤ 1185 ∧ (1185 - p) ^ 2 < 4 * 1185 :=
  by exact absurd he (by decide)
private theorem exists_1186 (he : Even 1186) : ∃ p : ℕ, p.Prime ∧ p ≤ 1186 ∧ (1186 - p) ^ 2 < 4 * 1186 :=
  ⟨1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (he : Even 1187) : ∃ p : ℕ, p.Prime ∧ p ≤ 1187 ∧ (1187 - p) ^ 2 < 4 * 1187 :=
  by exact absurd he (by decide)
private theorem exists_1188 (he : Even 1188) : ∃ p : ℕ, p.Prime ∧ p ≤ 1188 ∧ (1188 - p) ^ 2 < 4 * 1188 :=
  ⟨1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (he : Even 1189) : ∃ p : ℕ, p.Prime ∧ p ≤ 1189 ∧ (1189 - p) ^ 2 < 4 * 1189 :=
  by exact absurd he (by decide)
private theorem exists_1190 (he : Even 1190) : ∃ p : ℕ, p.Prime ∧ p ≤ 1190 ∧ (1190 - p) ^ 2 < 4 * 1190 :=
  ⟨1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (he : Even 1191) : ∃ p : ℕ, p.Prime ∧ p ≤ 1191 ∧ (1191 - p) ^ 2 < 4 * 1191 :=
  by exact absurd he (by decide)
private theorem exists_1192 (he : Even 1192) : ∃ p : ℕ, p.Prime ∧ p ≤ 1192 ∧ (1192 - p) ^ 2 < 4 * 1192 :=
  ⟨1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (he : Even 1193) : ∃ p : ℕ, p.Prime ∧ p ≤ 1193 ∧ (1193 - p) ^ 2 < 4 * 1193 :=
  by exact absurd he (by decide)
private theorem exists_1194 (he : Even 1194) : ∃ p : ℕ, p.Prime ∧ p ≤ 1194 ∧ (1194 - p) ^ 2 < 4 * 1194 :=
  ⟨1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (he : Even 1195) : ∃ p : ℕ, p.Prime ∧ p ≤ 1195 ∧ (1195 - p) ^ 2 < 4 * 1195 :=
  by exact absurd he (by decide)
private theorem exists_1196 (he : Even 1196) : ∃ p : ℕ, p.Prime ∧ p ≤ 1196 ∧ (1196 - p) ^ 2 < 4 * 1196 :=
  ⟨1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (he : Even 1197) : ∃ p : ℕ, p.Prime ∧ p ≤ 1197 ∧ (1197 - p) ^ 2 < 4 * 1197 :=
  by exact absurd he (by decide)
private theorem exists_1198 (he : Even 1198) : ∃ p : ℕ, p.Prime ∧ p ≤ 1198 ∧ (1198 - p) ^ 2 < 4 * 1198 :=
  ⟨1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (he : Even 1199) : ∃ p : ℕ, p.Prime ∧ p ≤ 1199 ∧ (1199 - p) ^ 2 < 4 * 1199 :=
  by exact absurd he (by decide)
private theorem exists_1200 (he : Even 1200) : ∃ p : ℕ, p.Prime ∧ p ≤ 1200 ∧ (1200 - p) ^ 2 < 4 * 1200 :=
  ⟨1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (he : Even 1201) : ∃ p : ℕ, p.Prime ∧ p ≤ 1201 ∧ (1201 - p) ^ 2 < 4 * 1201 :=
  by exact absurd he (by decide)
private theorem exists_1202 (he : Even 1202) : ∃ p : ℕ, p.Prime ∧ p ≤ 1202 ∧ (1202 - p) ^ 2 < 4 * 1202 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (he : Even 1203) : ∃ p : ℕ, p.Prime ∧ p ≤ 1203 ∧ (1203 - p) ^ 2 < 4 * 1203 :=
  by exact absurd he (by decide)

private theorem block_1054_1078 (n : ℕ) (hlo : 1054 ≤ n) (hhi : n ≤ 1078) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
private theorem block_1079_1103 (n : ℕ) (hlo : 1079 ≤ n) (hhi : n ≤ 1103) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
private theorem block_1104_1128 (n : ℕ) (hlo : 1104 ≤ n) (hhi : n ≤ 1128) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
private theorem block_1129_1153 (n : ℕ) (hlo : 1129 ≤ n) (hhi : n ≤ 1153) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
private theorem block_1154_1178 (n : ℕ) (hlo : 1154 ≤ n) (hhi : n ≤ 1178) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
private theorem block_1179_1203 (n : ℕ) (hlo : 1179 ≤ n) (hhi : n ≤ 1203) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0

private theorem of_range (n : ℕ) (hlo : 1054 ≤ n) (hN : n ≤ 1203) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 1079 with h1079 | h1079
  · exact block_1054_1078 n hlo (Nat.lt_succ_iff.mp h1079) h0
  rcases Nat.lt_or_ge n 1104 with h1104 | h1104
  · exact block_1079_1103 n h1079 (Nat.lt_succ_iff.mp h1104) h0
  rcases Nat.lt_or_ge n 1129 with h1129 | h1129
  · exact block_1104_1128 n h1104 (Nat.lt_succ_iff.mp h1129) h0
  rcases Nat.lt_or_ge n 1154 with h1154 | h1154
  · exact block_1129_1153 n h1129 (Nat.lt_succ_iff.mp h1154) h0
  rcases Nat.lt_or_ge n 1179 with h1179 | h1179
  · exact block_1154_1178 n h1154 (Nat.lt_succ_iff.mp h1179) h0
  exact block_1179_1203 n h1179 hN h0

def H1 : Prop := ∀ n : ℕ, 1053 < n → n ≤ 1203 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 1203 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1054 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1203
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
