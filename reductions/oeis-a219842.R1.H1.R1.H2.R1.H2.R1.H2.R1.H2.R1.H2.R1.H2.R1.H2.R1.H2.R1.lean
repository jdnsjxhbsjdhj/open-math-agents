import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1221 (cases in [1072, 1221]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1072 (hup : 1072 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1072 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1071, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hup : 1073 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1073 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1070, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hup : 1074 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1074 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1072, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hup : 1075 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1075 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (hup : 1076 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1076 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1074, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hup : 1077 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1077 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1076, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hup : 1078 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1078 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1075, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hup : 1079 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1079 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1071, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (hup : 1080 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1080 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1076, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hup : 1081 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1081 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hup : 1082 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1082 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hup : 1083 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1083 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hup : 1084 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1084 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hup : 1085 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1085 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1074, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hup : 1086 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1086 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1084, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hup : 1087 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1087 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hup : 1088 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1088 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hup : 1089 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1089 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hup : 1090 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1090 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hup : 1091 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1091 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hup : 1092 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1092 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1086, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hup : 1093 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1093 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hup : 1094 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1094 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hup : 1095 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1095 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (hup : 1096 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1096 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hup : 1097 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1097 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hup : 1098 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1098 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1095, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hup : 1099 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1099 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hup : 1100 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1100 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨12, 1088, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hup : 1101 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1101 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hup : 1102 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1102 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hup : 1103 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1103 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 1089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hup : 1104 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1104 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (hup : 1105 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1105 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1098, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hup : 1106 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1106 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hup : 1107 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1107 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hup : 1108 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1108 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1098, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hup : 1109 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1109 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hup : 1110 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1110 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hup : 1111 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1111 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hup : 1112 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1112 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hup : 1113 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1113 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hup : 1114 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1114 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hup : 1115 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1115 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hup : 1116 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1116 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hup : 1117 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1117 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hup : 1118 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1118 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hup : 1119 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1119 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hup : 1120 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1120 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hup : 1121 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1121 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hup : 1122 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1122 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hup : 1123 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1123 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨19, 1104, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hup : 1124 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1124 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hup : 1125 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1125 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hup : 1126 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1126 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hup : 1127 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1127 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨20, 1107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hup : 1128 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1128 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hup : 1129 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1129 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hup : 1130 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1130 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hup : 1131 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1131 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hup : 1132 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1132 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hup : 1133 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1133 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hup : 1134 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1134 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hup : 1135 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1135 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hup : 1136 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1136 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hup : 1137 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1137 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1136, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hup : 1138 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1138 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hup : 1139 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1139 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (hup : 1140 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1140 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hup : 1141 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1141 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hup : 1142 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1142 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hup : 1143 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1143 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hup : 1144 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1144 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (hup : 1145 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1145 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (hup : 1146 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1146 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hup : 1147 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1147 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hup : 1148 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1148 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hup : 1149 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1149 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1148, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hup : 1150 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1150 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hup : 1151 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1151 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hup : 1152 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1152 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (hup : 1153 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1153 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hup : 1154 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1154 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hup : 1155 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1155 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1154, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hup : 1156 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1156 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hup : 1157 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1157 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hup : 1158 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1158 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hup : 1159 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1159 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hup : 1160 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1160 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (hup : 1161 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1161 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1159, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hup : 1162 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1162 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hup : 1163 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1163 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hup : 1164 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1164 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1162, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (hup : 1165 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1165 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (hup : 1166 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1166 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1164, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hup : 1167 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1167 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (hup : 1168 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1168 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hup : 1169 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1169 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hup : 1170 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1170 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (hup : 1171 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1171 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hup : 1172 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1172 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨30, 1142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (hup : 1173 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1173 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hup : 1174 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1174 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hup : 1175 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1175 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hup : 1176 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1176 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1175, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (hup : 1177 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1177 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (hup : 1178 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1178 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hup : 1179 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1179 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hup : 1180 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1180 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨19, 1161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (hup : 1181 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1181 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hup : 1182 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1182 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hup : 1183 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1183 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hup : 1184 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1184 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hup : 1185 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1185 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (hup : 1186 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1186 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1185, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hup : 1187 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1187 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hup : 1188 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1188 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hup : 1189 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1189 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hup : 1190 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1190 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1182, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hup : 1191 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1191 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hup : 1192 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1192 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (hup : 1193 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1193 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hup : 1194 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1194 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hup : 1195 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1195 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1194, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hup : 1196 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1196 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hup : 1197 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1197 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hup : 1198 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1198 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hup : 1199 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1199 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hup : 1200 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1200 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (hup : 1201 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1201 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hup : 1202 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1202 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (hup : 1203 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1203 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (hup : 1204 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1204 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (hup : 1205 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1205 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (hup : 1206 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1206 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (hup : 1207 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1207 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨16, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (hup : 1208 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1208 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hup : 1209 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1209 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (hup : 1210 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1210 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (hup : 1211 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1211 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hup : 1212 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1212 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (hup : 1213 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1213 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hup : 1214 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1214 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (hup : 1215 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1215 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (hup : 1216 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1216 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hup : 1217 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1217 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1215, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hup : 1218 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1218 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 1204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (hup : 1219 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1219 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1218, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (hup : 1220 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1220 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 1211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hup : 1221 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1221 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1220, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1072_1096 (n : ℕ) (hlo : 1072 ≤ n) (hhi : n ≤ 1096) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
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
private theorem block_1097_1121 (n : ℕ) (hlo : 1097 ≤ n) (hhi : n ≤ 1121) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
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
private theorem block_1122_1146 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1146) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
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
private theorem block_1147_1171 (n : ℕ) (hlo : 1147 ≤ n) (hhi : n ≤ 1171) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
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
private theorem block_1172_1196 (n : ℕ) (hlo : 1172 ≤ n) (hhi : n ≤ 1196) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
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
private theorem block_1197_1221 (n : ℕ) (hlo : 1197 ≤ n) (hhi : n ≤ 1221) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0

private theorem of_range (n : ℕ) (hlo : 1072 ≤ n) (hN : n ≤ 1221) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1097 with h1097 | h1097
  · exact block_1072_1096 n hlo (Nat.lt_succ_iff.mp h1097) h0
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact block_1097_1121 n h1097 (Nat.lt_succ_iff.mp h1122) h0
  rcases Nat.lt_or_ge n 1147 with h1147 | h1147
  · exact block_1122_1146 n h1122 (Nat.lt_succ_iff.mp h1147) h0
  rcases Nat.lt_or_ge n 1172 with h1172 | h1172
  · exact block_1147_1171 n h1147 (Nat.lt_succ_iff.mp h1172) h0
  rcases Nat.lt_or_ge n 1197 with h1197 | h1197
  · exact block_1172_1196 n h1172 (Nat.lt_succ_iff.mp h1197) h0
  exact block_1197_1221 n h1197 hN h0

def H1 : Prop := ∀ n : ℕ, 1071 < n → n ≤ 1221 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1221 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1072 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1221
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
