import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1211 (cases in [1062, 1211]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1062 : ∃ a ≤ 1062, (24 * a + 17).Prime ∧ (24 * (1062 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ a ≤ 1063, (24 * a + 17).Prime ∧ (24 * (1063 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ a ≤ 1064, (24 * a + 17).Prime ∧ (24 * (1064 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ a ≤ 1065, (24 * a + 17).Prime ∧ (24 * (1065 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ a ≤ 1066, (24 * a + 17).Prime ∧ (24 * (1066 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ a ≤ 1067, (24 * a + 17).Prime ∧ (24 * (1067 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ a ≤ 1068, (24 * a + 17).Prime ∧ (24 * (1068 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ a ≤ 1069, (24 * a + 17).Prime ∧ (24 * (1069 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ a ≤ 1070, (24 * a + 17).Prime ∧ (24 * (1070 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ a ≤ 1071, (24 * a + 17).Prime ∧ (24 * (1071 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ a ≤ 1072, (24 * a + 17).Prime ∧ (24 * (1072 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ a ≤ 1073, (24 * a + 17).Prime ∧ (24 * (1073 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ a ≤ 1074, (24 * a + 17).Prime ∧ (24 * (1074 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ a ≤ 1075, (24 * a + 17).Prime ∧ (24 * (1075 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ a ≤ 1076, (24 * a + 17).Prime ∧ (24 * (1076 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ a ≤ 1077, (24 * a + 17).Prime ∧ (24 * (1077 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ a ≤ 1078, (24 * a + 17).Prime ∧ (24 * (1078 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ a ≤ 1079, (24 * a + 17).Prime ∧ (24 * (1079 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ a ≤ 1080, (24 * a + 17).Prime ∧ (24 * (1080 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ a ≤ 1081, (24 * a + 17).Prime ∧ (24 * (1081 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ a ≤ 1082, (24 * a + 17).Prime ∧ (24 * (1082 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ a ≤ 1083, (24 * a + 17).Prime ∧ (24 * (1083 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ a ≤ 1084, (24 * a + 17).Prime ∧ (24 * (1084 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ a ≤ 1085, (24 * a + 17).Prime ∧ (24 * (1085 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ a ≤ 1086, (24 * a + 17).Prime ∧ (24 * (1086 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ a ≤ 1087, (24 * a + 17).Prime ∧ (24 * (1087 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ a ≤ 1088, (24 * a + 17).Prime ∧ (24 * (1088 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ a ≤ 1089, (24 * a + 17).Prime ∧ (24 * (1089 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ a ≤ 1090, (24 * a + 17).Prime ∧ (24 * (1090 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ a ≤ 1091, (24 * a + 17).Prime ∧ (24 * (1091 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ a ≤ 1092, (24 * a + 17).Prime ∧ (24 * (1092 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ a ≤ 1093, (24 * a + 17).Prime ∧ (24 * (1093 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ a ≤ 1094, (24 * a + 17).Prime ∧ (24 * (1094 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ a ≤ 1095, (24 * a + 17).Prime ∧ (24 * (1095 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ a ≤ 1096, (24 * a + 17).Prime ∧ (24 * (1096 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ a ≤ 1097, (24 * a + 17).Prime ∧ (24 * (1097 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ a ≤ 1098, (24 * a + 17).Prime ∧ (24 * (1098 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ a ≤ 1099, (24 * a + 17).Prime ∧ (24 * (1099 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ a ≤ 1100, (24 * a + 17).Prime ∧ (24 * (1100 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ a ≤ 1101, (24 * a + 17).Prime ∧ (24 * (1101 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ a ≤ 1102, (24 * a + 17).Prime ∧ (24 * (1102 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ a ≤ 1103, (24 * a + 17).Prime ∧ (24 * (1103 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ a ≤ 1104, (24 * a + 17).Prime ∧ (24 * (1104 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ a ≤ 1105, (24 * a + 17).Prime ∧ (24 * (1105 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ a ≤ 1106, (24 * a + 17).Prime ∧ (24 * (1106 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ a ≤ 1107, (24 * a + 17).Prime ∧ (24 * (1107 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ a ≤ 1108, (24 * a + 17).Prime ∧ (24 * (1108 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ a ≤ 1109, (24 * a + 17).Prime ∧ (24 * (1109 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ a ≤ 1110, (24 * a + 17).Prime ∧ (24 * (1110 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ a ≤ 1111, (24 * a + 17).Prime ∧ (24 * (1111 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ a ≤ 1112, (24 * a + 17).Prime ∧ (24 * (1112 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ a ≤ 1113, (24 * a + 17).Prime ∧ (24 * (1113 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ a ≤ 1114, (24 * a + 17).Prime ∧ (24 * (1114 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ a ≤ 1115, (24 * a + 17).Prime ∧ (24 * (1115 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ a ≤ 1116, (24 * a + 17).Prime ∧ (24 * (1116 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ a ≤ 1117, (24 * a + 17).Prime ∧ (24 * (1117 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ a ≤ 1118, (24 * a + 17).Prime ∧ (24 * (1118 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ a ≤ 1119, (24 * a + 17).Prime ∧ (24 * (1119 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ a ≤ 1120, (24 * a + 17).Prime ∧ (24 * (1120 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ a ≤ 1121, (24 * a + 17).Prime ∧ (24 * (1121 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ a ≤ 1122, (24 * a + 17).Prime ∧ (24 * (1122 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ a ≤ 1123, (24 * a + 17).Prime ∧ (24 * (1123 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ a ≤ 1124, (24 * a + 17).Prime ∧ (24 * (1124 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ a ≤ 1125, (24 * a + 17).Prime ∧ (24 * (1125 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ a ≤ 1126, (24 * a + 17).Prime ∧ (24 * (1126 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ a ≤ 1127, (24 * a + 17).Prime ∧ (24 * (1127 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ a ≤ 1128, (24 * a + 17).Prime ∧ (24 * (1128 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ a ≤ 1129, (24 * a + 17).Prime ∧ (24 * (1129 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ a ≤ 1130, (24 * a + 17).Prime ∧ (24 * (1130 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ a ≤ 1131, (24 * a + 17).Prime ∧ (24 * (1131 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ a ≤ 1132, (24 * a + 17).Prime ∧ (24 * (1132 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ a ≤ 1133, (24 * a + 17).Prime ∧ (24 * (1133 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ a ≤ 1134, (24 * a + 17).Prime ∧ (24 * (1134 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ a ≤ 1135, (24 * a + 17).Prime ∧ (24 * (1135 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ a ≤ 1136, (24 * a + 17).Prime ∧ (24 * (1136 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ a ≤ 1137, (24 * a + 17).Prime ∧ (24 * (1137 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ a ≤ 1138, (24 * a + 17).Prime ∧ (24 * (1138 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ a ≤ 1139, (24 * a + 17).Prime ∧ (24 * (1139 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ a ≤ 1140, (24 * a + 17).Prime ∧ (24 * (1140 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ a ≤ 1141, (24 * a + 17).Prime ∧ (24 * (1141 - a) + 5).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ a ≤ 1142, (24 * a + 17).Prime ∧ (24 * (1142 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ a ≤ 1143, (24 * a + 17).Prime ∧ (24 * (1143 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ a ≤ 1144, (24 * a + 17).Prime ∧ (24 * (1144 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ a ≤ 1145, (24 * a + 17).Prime ∧ (24 * (1145 - a) + 5).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ a ≤ 1146, (24 * a + 17).Prime ∧ (24 * (1146 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ a ≤ 1147, (24 * a + 17).Prime ∧ (24 * (1147 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ a ≤ 1148, (24 * a + 17).Prime ∧ (24 * (1148 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ a ≤ 1149, (24 * a + 17).Prime ∧ (24 * (1149 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ a ≤ 1150, (24 * a + 17).Prime ∧ (24 * (1150 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ a ≤ 1151, (24 * a + 17).Prime ∧ (24 * (1151 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ a ≤ 1152, (24 * a + 17).Prime ∧ (24 * (1152 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ a ≤ 1153, (24 * a + 17).Prime ∧ (24 * (1153 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ a ≤ 1154, (24 * a + 17).Prime ∧ (24 * (1154 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ a ≤ 1155, (24 * a + 17).Prime ∧ (24 * (1155 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ a ≤ 1156, (24 * a + 17).Prime ∧ (24 * (1156 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ a ≤ 1157, (24 * a + 17).Prime ∧ (24 * (1157 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ a ≤ 1158, (24 * a + 17).Prime ∧ (24 * (1158 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ a ≤ 1159, (24 * a + 17).Prime ∧ (24 * (1159 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ a ≤ 1160, (24 * a + 17).Prime ∧ (24 * (1160 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ a ≤ 1161, (24 * a + 17).Prime ∧ (24 * (1161 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ a ≤ 1162, (24 * a + 17).Prime ∧ (24 * (1162 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ a ≤ 1163, (24 * a + 17).Prime ∧ (24 * (1163 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ a ≤ 1164, (24 * a + 17).Prime ∧ (24 * (1164 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ a ≤ 1165, (24 * a + 17).Prime ∧ (24 * (1165 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ a ≤ 1166, (24 * a + 17).Prime ∧ (24 * (1166 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ a ≤ 1167, (24 * a + 17).Prime ∧ (24 * (1167 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ a ≤ 1168, (24 * a + 17).Prime ∧ (24 * (1168 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ a ≤ 1169, (24 * a + 17).Prime ∧ (24 * (1169 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ a ≤ 1170, (24 * a + 17).Prime ∧ (24 * (1170 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ a ≤ 1171, (24 * a + 17).Prime ∧ (24 * (1171 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ a ≤ 1172, (24 * a + 17).Prime ∧ (24 * (1172 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ a ≤ 1173, (24 * a + 17).Prime ∧ (24 * (1173 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ a ≤ 1174, (24 * a + 17).Prime ∧ (24 * (1174 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ a ≤ 1175, (24 * a + 17).Prime ∧ (24 * (1175 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ a ≤ 1176, (24 * a + 17).Prime ∧ (24 * (1176 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ a ≤ 1177, (24 * a + 17).Prime ∧ (24 * (1177 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ a ≤ 1178, (24 * a + 17).Prime ∧ (24 * (1178 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ a ≤ 1179, (24 * a + 17).Prime ∧ (24 * (1179 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ a ≤ 1180, (24 * a + 17).Prime ∧ (24 * (1180 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ a ≤ 1181, (24 * a + 17).Prime ∧ (24 * (1181 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ a ≤ 1182, (24 * a + 17).Prime ∧ (24 * (1182 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ a ≤ 1183, (24 * a + 17).Prime ∧ (24 * (1183 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ a ≤ 1184, (24 * a + 17).Prime ∧ (24 * (1184 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ a ≤ 1185, (24 * a + 17).Prime ∧ (24 * (1185 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ a ≤ 1186, (24 * a + 17).Prime ∧ (24 * (1186 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ a ≤ 1187, (24 * a + 17).Prime ∧ (24 * (1187 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ a ≤ 1188, (24 * a + 17).Prime ∧ (24 * (1188 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ a ≤ 1189, (24 * a + 17).Prime ∧ (24 * (1189 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ a ≤ 1190, (24 * a + 17).Prime ∧ (24 * (1190 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ a ≤ 1191, (24 * a + 17).Prime ∧ (24 * (1191 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ a ≤ 1192, (24 * a + 17).Prime ∧ (24 * (1192 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ a ≤ 1193, (24 * a + 17).Prime ∧ (24 * (1193 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ a ≤ 1194, (24 * a + 17).Prime ∧ (24 * (1194 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ a ≤ 1195, (24 * a + 17).Prime ∧ (24 * (1195 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ a ≤ 1196, (24 * a + 17).Prime ∧ (24 * (1196 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ a ≤ 1197, (24 * a + 17).Prime ∧ (24 * (1197 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ a ≤ 1198, (24 * a + 17).Prime ∧ (24 * (1198 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ a ≤ 1199, (24 * a + 17).Prime ∧ (24 * (1199 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ a ≤ 1200, (24 * a + 17).Prime ∧ (24 * (1200 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ a ≤ 1201, (24 * a + 17).Prime ∧ (24 * (1201 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ a ≤ 1202, (24 * a + 17).Prime ∧ (24 * (1202 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ a ≤ 1203, (24 * a + 17).Prime ∧ (24 * (1203 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ a ≤ 1204, (24 * a + 17).Prime ∧ (24 * (1204 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ a ≤ 1205, (24 * a + 17).Prime ∧ (24 * (1205 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ a ≤ 1206, (24 * a + 17).Prime ∧ (24 * (1206 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ a ≤ 1207, (24 * a + 17).Prime ∧ (24 * (1207 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ a ≤ 1208, (24 * a + 17).Prime ∧ (24 * (1208 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ a ≤ 1209, (24 * a + 17).Prime ∧ (24 * (1209 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ a ≤ 1210, (24 * a + 17).Prime ∧ (24 * (1210 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ a ≤ 1211, (24 * a + 17).Prime ∧ (24 * (1211 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩

private theorem block_1062_1086 (k : ℕ) (hlo : 1062 ≤ k) (hhi : k ≤ 1086) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1087_1111 (k : ℕ) (hlo : 1087 ≤ k) (hhi : k ≤ 1111) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1112_1136 (k : ℕ) (hlo : 1112 ≤ k) (hhi : k ≤ 1136) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1137_1161 (k : ℕ) (hlo : 1137 ≤ k) (hhi : k ≤ 1161) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1162_1186 (k : ℕ) (hlo : 1162 ≤ k) (hhi : k ≤ 1186) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1187_1211 (k : ℕ) (hlo : 1187 ≤ k) (hhi : k ≤ 1211) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211

private theorem of_range (k : ℕ) (hlo : 1062 ≤ k) (hN : k ≤ 1211) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 1087 with h1087 | h1087
  · exact block_1062_1086 k hlo (Nat.lt_succ_iff.mp h1087)
  rcases Nat.lt_or_ge k 1112 with h1112 | h1112
  · exact block_1087_1111 k h1087 (Nat.lt_succ_iff.mp h1112)
  rcases Nat.lt_or_ge k 1137 with h1137 | h1137
  · exact block_1112_1136 k h1112 (Nat.lt_succ_iff.mp h1137)
  rcases Nat.lt_or_ge k 1162 with h1162 | h1162
  · exact block_1137_1161 k h1137 (Nat.lt_succ_iff.mp h1162)
  rcases Nat.lt_or_ge k 1187 with h1187 | h1187
  · exact block_1162_1186 k h1162 (Nat.lt_succ_iff.mp h1187)
  exact block_1187_1211 k h1187 hN

def H1 : Prop := ∀ k : ℕ, 1061 < k → k ≤ 1211 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 1211 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1062 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1211
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
